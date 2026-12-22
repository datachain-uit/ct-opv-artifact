// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

/// @title VETO v3: VetoV2DA with pull payments, commit-reveal objections, a split bond and demands bounded in time
/// @notice A copy of VetoV2DA.sol (every gate unchanged) that removes three economic / liveness defects found by review
/// (E15):
///   D1 (bounty theft, self-refutation). In VetoV2DA the bond goes to msg.sender of the winning objection or forfeit:
///      a copier who sees an objection in the mempool can front-run it with the same calldata, and a cheating prover
///      can refute its own false header and recover its whole bond (cheating costs gas only). Here an objection is
///      COMMITTED first, c = keccak256(abi.encode(id, gateKind, q, r, objector, salt)), while the header is open and
///      block <= deadline, and REVEALED (the old objection plus `salt`) at least one block later and at most
///      `revealWindow` blocks after the commitment, by the committer only (msg.sender is inside c). The bounty goes to
///      the revealer = the committer. A copier who sees a reveal has no older commitment of its own to that gate, and
///      the header is refuted when the reveal is mined. And the winner of a refutation (by gate or by forfeit) is
///      credited bond/2 only; bond - bond/2 is BURNED (kept in this contract forever, counted in `burned`, never
///      withdrawable by anyone): a prover who refutes itself recovers at most half its bond.
///   D2 (push payments). In VetoV2DA `forfeit`, `settle`, `reclaim` and the objections pay by a call; a demander
///      contract that reverts on receive makes its forfeit revert forever, so the header stays Open with a demand open,
///      `settle` is DemandsOpen forever and every escrowed demand bond is frozen. Here NO state transition moves value:
///      every payment is a CREDIT in `credits`, and `withdraw()` sends the caller's own credit. A receiver that
///      reverts can only fail its own withdrawal.
///   D3 (unbounded delay in practice). In VetoV2DA demands are accepted until the EXTENDED deadline, so a griefer can
///      delay settlement by m * (responseWindow + window) blocks. Here demands are accepted only until the ORIGINAL
///      deadline `deadline0` (stored), batched (`demand(id, js)`, `supply(id, js, records, paths)`); `supply` still
///      extends the objection deadline to max(deadline, block + window), so objectors can use a supplied record.
///      Bound: every demand is made at b <= deadline0 and supplied at s <= b + responseWindow <= deadline0 +
///      responseWindow, so deadline <= deadline0 + responseWindow + window, and settle needs block > deadline +
///      revealWindow: the delay beyond the original deadline is at most responseWindow + window + revealWindow,
///      whatever m. (Settlement of a header with no demand: deadline0 + revealWindow + 1.)
///
/// Decisions (see E15 REPORT.md):
///   - burn = keep bond - bond/2 locked in this contract (`burned` counts it) rather than a transfer to address(0):
///     no external call, so nothing can fail, and the invariant balance == sum of credits + escrow + live bonds +
///     burned stays checkable. No recipient is used because any recipient a cheating prover could be or collude with
///     would reopen self-refutation.
///   - a supply batch is atomic: an element with a wrong record, length or path, or with no demand ever made, or
///     past its response deadline, reverts the whole batch. An element whose demand is already SUPPLIED (by anyone,
///     e.g. a front-runner who copied part of the batch) is skipped, so that nobody can make an honest batch fail by
///     supplying one of its records first; a batch that supplies nothing new reverts NothingSupplied.
///   - a demand batch is atomic: wrong total value (BadBond), an index out of range, a duplicate (within the batch or
///     with an earlier demand: AlreadyDemanded / AlreadySupplied) reverts the whole batch.
///   - a commitment is unique (AlreadyCommitted); copying someone else's commitment value only records it earlier,
///     which can only help its owner, because the reveal recomputes c with msg.sender.
///   - demands are escrowed as in VetoV2DA: to the prover at settle, back to the demanders (reclaim / forfeit refund)
///     if the header ends refuted; a forfeit that refutes credits the demander bond/2 + its demand bond.
///
/// Original VetoV2DA / VetoV2 description follows (records, gates).
///
/// Records (all words are 32 bytes, big-endian; a word is reduced mod p where arithmetic is done, never rejected):
///   index r                 REC_S[r]    = root_r || S_r                         0 <= r < M
///   index M                 REC_FIN     = c_0 .. c_{D-1} || S_fin || W || S_q
///   index M+1+q             REC_Q[q]    = I_q                                   0 <= q < t
///   index M+1+t+2(qM+r)     REC_V[q][r] = the k values of leaf i_{q,r} of round r
///   index M+1+t+2(qM+r)+1   REC_B[q][r] = the depth_r siblings of that leaf, bottom-up
/// with i_{q,r} = I_q mod 2^depth_r and depth_r = n0 - kappa*(r+1).
contract VetoV3 {
    /// The scalar field of BLS12-381. 2-adicity 32.
    uint256 internal constant P = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001;

    // ------------------------------------------------------------ public parameters (one deployment, one set)
    uint256 public immutable w0;
    uint256 public immutable n0;
    uint256 public immutable kappa;
    uint256 public immutable M;
    uint256 public immutable t;
    uint256 public immutable g;
    uint256 public immutable D;
    bytes32 public immutable ppDigest;
    uint256 public immutable k;
    uint256 public immutable zetaInv;
    uint256 public immutable m;
    uint256 public immutable h;
    // the game
    uint256 public immutable window;         // challenge window, in blocks
    uint256 public immutable bond;           // exact bond a prover stakes with a header, in wei
    uint256 public immutable responseWindow; // blocks a demanded record may take to be supplied
    uint256 public immutable demandBond;     // exact bond per demanded record, in wei
    uint256 public immutable revealWindow;   // blocks after a commitment in which it may be revealed

    enum Status { None, Open, Accepted, Refuted }

    struct Header {
        bytes32 statement;   // root_0
        bytes32 commitment;  // C
        address prover;
        uint48 deadline;     // last block of commitments; extended by `supply`
        uint48 deadline0;    // the original deadline: last block of demands
        Status status;
        uint16 openDemands;
        uint16 supplied;
    }

    mapping(bytes32 => Header) public headers;

    uint8 internal constant D_NONE = 0;
    uint8 internal constant D_OPEN = 1;
    uint8 internal constant D_SUPPLIED = 2;
    uint8 internal constant D_FORFEITED = 3;
    uint8 internal constant D_RECLAIMED = 4;

    struct Demand {
        address demander;
        uint64 responseDeadline;
        uint8 state;
    }

    mapping(bytes32 => mapping(uint256 => Demand)) public demands;

    /// commitment c => block in which it was made (0: none)
    mapping(bytes32 => uint256) public commitBlock;
    /// pull payments: wei each address may withdraw
    mapping(address => uint256) public credits;
    /// wei burned (locked here forever)
    uint256 public burned;

    uint8 internal constant GATE_T = 1;
    uint8 internal constant GATE_FIN = 2;
    uint8 internal constant GATE_QI = 3;
    uint8 internal constant GATE_PATH = 4;
    uint8 internal constant GATE_FOLD = 5;

    event Posted(bytes32 indexed id, address indexed prover, bytes32 statement, bytes32 commitment, uint64 deadline);
    event Refuted(bytes32 indexed id, address indexed objector, uint8 gate, uint256 q, uint256 r);
    event Accepted(bytes32 indexed id);
    event Committed(bytes32 indexed id, bytes32 indexed c, address indexed objector);
    event Demanded(bytes32 indexed id, uint256 indexed j, address indexed demander, uint64 responseDeadline);
    event Supplied(bytes32 indexed id, uint256 indexed j, bytes record);
    event Forfeited(bytes32 indexed id, uint256 indexed j, address indexed demander);
    event DemandRefunded(bytes32 indexed id, uint256 indexed j, address indexed demander);
    event Reclaimed(bytes32 indexed id, address indexed demander, uint256 count);
    event Withdrawn(address indexed to, uint256 amount);

    error BadParameters();
    error BadBond();
    error AlreadyPosted();
    error UnknownHeader();
    error AlreadySettled();
    error WindowClosed();
    error WindowOpen();
    error IndexOutOfRange();
    error WrongRecordLength();
    error WrongPathLength();
    error BadOpening();
    error GateHolds();
    error TransferFailed();
    error AlreadyDemanded();
    error AlreadySupplied();
    error NoOpenDemand();
    error ResponseClosed();
    error ResponseOpen();
    error DemandsOpen();
    error NotRefuted();
    error NothingToReclaim();
    error EmptyBatch();
    error BatchLengthMismatch();
    error NothingSupplied();
    error AlreadyCommitted();
    error NoCommitment();
    error RevealTooEarly();
    error RevealClosed();
    error NothingToWithdraw();

    constructor(
        uint256 n0_, uint256 kappa_, uint256 M_, uint256 t_, uint256 g_, uint256 D_,
        uint256 w0_, uint256 window_, uint256 bond_, uint256 responseWindow_, uint256 demandBond_, uint256 revealWindow_
    ) {
        if (n0_ == 0 || n0_ > 32 || kappa_ == 0 || M_ == 0 || kappa_ * M_ > n0_) revert BadParameters();
        if (t_ == 0 || t_ > type(uint32).max || g_ > 255) revert BadParameters();
        if (D_ == 0 || 2 * D_ > (uint256(1) << (n0_ - kappa_ * M_))) revert BadParameters();
        if (window_ == 0 || window_ > type(uint32).max) revert BadParameters();
        if (w0_ == 0 || w0_ >= P || _pow(w0_, uint256(1) << (n0_ - 1)) != P - 1) revert BadParameters();
        if (responseWindow_ == 0 || responseWindow_ > type(uint32).max) revert BadParameters();
        if (revealWindow_ == 0 || revealWindow_ > type(uint32).max) revert BadParameters();

        n0 = n0_; kappa = kappa_; M = M_; t = t_; g = g_; D = D_; w0 = w0_;
        window = window_; bond = bond_;
        responseWindow = responseWindow_; demandBond = demandBond_; revealWindow = revealWindow_;
        ppDigest = keccak256(abi.encode(P, w0_, n0_, kappa_, M_, t_, g_, D_));
        k = uint256(1) << kappa_;
        zetaInv = _pow(w0_, (uint256(1) << n0_) - (uint256(1) << (n0_ - kappa_)));
        uint256 m_ = M_ + 1 + t_ + 2 * t_ * M_;
        if (m_ > type(uint16).max) revert BadParameters();
        m = m_;
        uint256 h_ = 0;
        while ((uint256(1) << h_) < m_) ++h_;
        h = h_;
    }

    // ------------------------------------------------------------------ the optimistic path

    function post(bytes32 statement, bytes32 commitment) external payable returns (bytes32 id) {
        if (msg.value != bond) revert BadBond();
        id = keccak256(abi.encode(statement, commitment, msg.sender));
        Header storage hd = headers[id];
        if (hd.status != Status.None) revert AlreadyPosted();
        uint64 deadline = uint64(block.number + window);
        hd.statement = statement;
        hd.commitment = commitment;
        hd.prover = msg.sender;
        hd.deadline = uint48(deadline);
        hd.deadline0 = uint48(deadline);
        hd.status = Status.Open;
        emit Posted(id, msg.sender, statement, commitment, deadline);
    }

    /// @notice After deadline + revealWindow (so that every commitment made by the deadline could be revealed), with
    /// no open demand: accepted; the prover is credited its bond plus the escrowed demand bonds of supplied records.
    function settle(bytes32 id) external {
        Header storage hd = headers[id];
        Status s = hd.status;
        if (s == Status.None) revert UnknownHeader();
        if (s != Status.Open) revert AlreadySettled();
        if (block.number <= uint256(hd.deadline) + revealWindow) revert WindowOpen();
        if (hd.openDemands != 0) revert DemandsOpen();
        hd.status = Status.Accepted;
        emit Accepted(id);
        credits[hd.prover] += bond + uint256(hd.supplied) * demandBond;
    }

    /// @notice Send the caller its whole credit. The only function that moves value out; it changes no game state.
    function withdraw() external {
        uint256 amount = credits[msg.sender];
        if (amount == 0) revert NothingToWithdraw();
        credits[msg.sender] = 0;
        emit Withdrawn(msg.sender, amount);
        (bool ok, ) = payable(msg.sender).call{value: amount}("");
        if (!ok) revert TransferFailed();
    }

    // ------------------------------------------------------------------ data availability

    /// @notice Demand the records `js` of header `id`, staking exactly js.length * demandBond. Only while the header is
    /// open and block <= the ORIGINAL deadline. At most one demand per record per header, ever. Atomic.
    function demand(bytes32 id, uint256[] calldata js) external payable {
        Header storage hd = headers[id];
        Status s = hd.status;
        if (s == Status.None) revert UnknownHeader();
        if (s != Status.Open) revert AlreadySettled();
        if (block.number > hd.deadline0) revert WindowClosed();
        uint256 n = js.length;
        if (n == 0) revert EmptyBatch();
        if (msg.value != n * demandBond) revert BadBond();
        uint64 rd = uint64(block.number + responseWindow);
        uint256 mm = m;
        mapping(uint256 => Demand) storage ds = demands[id];
        for (uint256 i = 0; i < n; ++i) {
            uint256 j = js[i];
            if (j >= mm) revert IndexOutOfRange();
            Demand storage dm = ds[j];
            uint8 st = dm.state;
            if (st == D_OPEN) revert AlreadyDemanded();
            if (st == D_SUPPLIED) revert AlreadySupplied();
            dm.demander = msg.sender;
            dm.responseDeadline = rd;
            dm.state = D_OPEN;
            emit Demanded(id, j, msg.sender, rd);
        }
        hd.openDemands += uint16(n);   // n <= m < 2^16 here: each j was new and < m
    }

    /// @notice Supply records `js` with their paths (h siblings each, bottom-up). Anyone may call. Atomic, except that
    /// an element whose demand is already supplied is skipped; a batch that supplies nothing new reverts.
    function supply(bytes32 id, uint256[] calldata js, bytes[] calldata records, bytes32[][] calldata paths) external {
        Header storage hd = headers[id];
        Status s = hd.status;
        if (s == Status.None) revert UnknownHeader();
        if (s != Status.Open) revert AlreadySettled();
        uint256 n = js.length;
        if (n == 0) revert EmptyBatch();
        if (records.length != n || paths.length != n) revert BatchLengthMismatch();
        bytes32 c = hd.commitment;
        uint256 hh = h;
        uint256 fresh = 0;
        mapping(uint256 => Demand) storage ds = demands[id];
        for (uint256 i = 0; i < n; ++i) {
            uint256 j = js[i];
            Demand storage dm = ds[j];
            uint8 st = dm.state;
            if (st == D_SUPPLIED) continue;
            if (st != D_OPEN) revert NoOpenDemand();          // also covers j >= m
            if (block.number > dm.responseDeadline) revert ResponseClosed();
            if (paths[i].length != hh) revert WrongPathLength();
            _open(c, j, _recordLength(j), records[i], paths[i], 0);
            dm.state = D_SUPPLIED;
            ++fresh;
            emit Supplied(id, j, records[i]);
        }
        if (fresh == 0) revert NothingSupplied();
        hd.openDemands -= uint16(fresh);
        hd.supplied += uint16(fresh);
        uint256 ext = block.number + window;
        if (ext > hd.deadline) hd.deadline = uint48(ext);
    }

    /// @notice After the response deadline of an unanswered demand: if the header is open it is refuted, the demander
    /// is credited bond/2 + its demand bond and bond - bond/2 is burned; if it was already refuted, the demand bond is
    /// credited back. Anyone may call; the credit always goes to the demander.
    function forfeit(bytes32 id, uint256 j) external {
        Header storage hd = headers[id];
        Status s = hd.status;
        if (s == Status.None) revert UnknownHeader();
        Demand storage dm = demands[id][j];
        if (dm.state != D_OPEN) revert NoOpenDemand();
        if (block.number <= dm.responseDeadline) revert ResponseOpen();
        address demander = dm.demander;
        dm.state = D_FORFEITED;
        hd.openDemands -= 1;
        if (s == Status.Open) {
            hd.status = Status.Refuted;
            emit Forfeited(id, j, demander);
            uint256 half = bond / 2;
            credits[demander] += half + demandBond;
            burned += bond - half;
        } else {
            emit DemandRefunded(id, j, demander);
            credits[demander] += demandBond;
        }
    }

    function reclaim(bytes32 id, uint256[] calldata js) external {
        if (headers[id].status != Status.Refuted) revert NotRefuted();
        uint256 n = js.length;
        if (n == 0) revert NothingToReclaim();
        mapping(uint256 => Demand) storage ds = demands[id];
        for (uint256 i = 0; i < n; ++i) {
            Demand storage dm = ds[js[i]];
            if (dm.state != D_SUPPLIED || dm.demander != msg.sender) revert NothingToReclaim();
            dm.state = D_RECLAIMED;
        }
        emit Reclaimed(id, msg.sender, n);
        credits[msg.sender] += n * demandBond;
    }

    // ------------------------------------------------------------------ commit-reveal

    /// @notice Commit to an objection: c = keccak256(abi.encode(id, uint8 gateKind, q, r, msg.sender, salt)).
    function commitObjection(bytes32 id, bytes32 c) external {
        Header storage hd = headers[id];
        Status s = hd.status;
        if (s == Status.None) revert UnknownHeader();
        if (s != Status.Open) revert AlreadySettled();
        if (block.number > hd.deadline) revert WindowClosed();
        if (commitBlock[c] != 0) revert AlreadyCommitted();
        commitBlock[c] = block.number;
        emit Committed(id, c, msg.sender);
    }

    // ------------------------------------------------------------------ reveals, one function per gate kind
    // As in VetoV2, plus `salt`; the gate index is (q, r) with q = 0 for T and FIN, r = 0 for FIN and QI.
    // `salt` is the last argument, except in objectFold where it is the second: objectPath and objectFold with the
    // same argument types share one ABI decoder of 14 stack slots, which solc (viaIR, the settings of E12/E14) cannot
    // compile ("too deep in the stack"); distinct argument orders give distinct decoders. Nothing else differs.

    function objectT(bytes32 id, uint256 r, bytes calldata recPrev, bytes calldata recCur, bytes32[] calldata paths, bytes32 salt)
        external
    {
        Header storage hd = _reveal(id, GATE_T, 0, r, salt);
        if (r >= M) revert IndexOutOfRange();
        bytes32 c = hd.commitment;
        bool holds;
        if (r == 0) {
            if (recPrev.length != 0) revert WrongRecordLength();
            _paths(paths, 1);
            _open(c, 0, 64, recCur, paths, 0);
            bytes32 root0 = _word(recCur, 0);
            holds = root0 == hd.statement && _word(recCur, 1) == keccak256(abi.encodePacked(ppDigest, root0));
        } else {
            _paths(paths, 2);
            _open(c, r - 1, 64, recPrev, paths, 0);
            _open(c, r, 64, recCur, paths, 1);
            holds = _word(recCur, 1) == keccak256(abi.encodePacked(_word(recPrev, 1), _word(recCur, 0)));
        }
        if (holds) revert GateHolds();
        _win(hd, id, GATE_T, 0, r);
    }

    function objectFin(bytes32 id, bytes calldata recS, bytes calldata recFin, bytes32[] calldata paths, bytes32 salt) external {
        Header storage hd = _reveal(id, GATE_FIN, 0, 0, salt);
        bytes32 c = hd.commitment;
        uint256 d = D;
        _paths(paths, 2);
        _open(c, M - 1, 64, recS, paths, 0);
        _open(c, M, 32 * (d + 3), recFin, paths, 1);
        bytes32 sFin = _word(recFin, d);
        bytes32 sQ = _word(recFin, d + 2);
        bool holds = sFin == keccak256(abi.encodePacked(_word(recS, 1), recFin[0:32 * d]))
            && sQ == keccak256(abi.encodePacked(sFin, _word(recFin, d + 1)))
            && (uint256(sQ) >> (256 - g)) == 0;
        if (holds) revert GateHolds();
        _win(hd, id, GATE_FIN, 0, 0);
    }

    function objectQI(bytes32 id, uint256 q, bytes calldata recFin, bytes calldata recQ, bytes32[] calldata paths, bytes32 salt)
        external
    {
        Header storage hd = _reveal(id, GATE_QI, q, 0, salt);
        if (q >= t) revert IndexOutOfRange();
        bytes32 c = hd.commitment;
        uint256 d = D;
        _paths(paths, 2);
        _open(c, M, 32 * (d + 3), recFin, paths, 0);
        _open(c, M + 1 + q, 32, recQ, paths, 1);
        uint256 want = uint256(keccak256(abi.encodePacked(_word(recFin, d + 2), uint64(q))))
            & ((uint256(1) << (n0 - kappa)) - 1);
        if (uint256(_word(recQ, 0)) == want) revert GateHolds();
        _win(hd, id, GATE_QI, q, 0);
    }

    function objectPath(
        bytes32 id, uint256 q, uint256 r,
        bytes calldata recQ, bytes calldata recV, bytes calldata recB, bytes calldata recS,
        bytes32[] calldata paths, bytes32 salt
    ) external {
        _reveal(id, GATE_PATH, q, r, salt);
        _path(id, q, r, recQ, recV, recB, recS, paths);
    }

    /// @dev PATH(q, r) after the commitment check (split out of objectPath only to keep the stack shallow).
    function _path(
        bytes32 id, uint256 q, uint256 r,
        bytes calldata recQ, bytes calldata recV, bytes calldata recB, bytes calldata recS, bytes32[] calldata paths
    ) private {
        Header storage hd = headers[id];
        if (q >= t || r >= M) revert IndexOutOfRange();
        bytes32 c = hd.commitment;
        uint256 depth = n0 - kappa * (r + 1);
        uint256 iv = M + 1 + t + 2 * (q * M + r);
        _paths(paths, 4);
        _open(c, M + 1 + q, 32, recQ, paths, 0);
        _open(c, iv, 32 * k, recV, paths, 1);
        _open(c, iv + 1, 32 * depth, recB, paths, 2);
        _open(c, r, 64, recS, paths, 3);
        uint256 i = uint256(_word(recQ, 0)) & ((uint256(1) << depth) - 1);
        bytes32 node = _leaf(recV);
        for (uint256 lvl = 0; lvl < depth; ++lvl) {
            bytes32 sib = _word(recB, lvl);
            node = ((i >> lvl) & 1) == 0 ? _node(node, sib) : _node(sib, node);
        }
        if (node == _word(recS, 0)) revert GateHolds();
        _win(hd, id, GATE_PATH, q, r);
    }

    function objectFold(
        bytes32 id, bytes32 salt, uint256 q, uint256 r,
        bytes calldata recQ, bytes calldata recV, bytes calldata recS, bytes calldata recT,
        bytes32[] calldata paths
    ) external {
        _reveal(id, GATE_FOLD, q, r, salt);
        if (q >= t || r >= M) revert IndexOutOfRange();
        _openFold(headers[id].commitment, q, r, recQ, recV, recS, recT, paths);
        if (_foldHolds(r, recQ, recV, recS, recT)) revert GateHolds();
        _win(headers[id], id, GATE_FOLD, q, r);
    }

    /// @dev The four openings of FOLD(q, r) (split out of objectFold only to keep the stack shallow; same checks).
    function _openFold(
        bytes32 c, uint256 q, uint256 r,
        bytes calldata recQ, bytes calldata recV, bytes calldata recS, bytes calldata recT, bytes32[] calldata paths
    ) private view {
        uint256 iv = M + 1 + t + 2 * (q * M + r);
        _paths(paths, 4);
        _open(c, M + 1 + q, 32, recQ, paths, 0);
        _open(c, iv, 32 * k, recV, paths, 1);
        _open(c, r, 64, recS, paths, 2);
        if (r == M - 1) _open(c, M, 32 * (D + 3), recT, paths, 3);
        else _open(c, iv + 2, 32 * k, recT, paths, 3);
    }

    /// @dev The FOLD gate itself, as in VetoV2.
    function _foldHolds(uint256 r, bytes calldata recQ, bytes calldata recV, bytes calldata recS, bytes calldata recT)
        private view returns (bool)
    {
        bool last = r == M - 1;
        uint256 depth = n0 - kappa * (r + 1);
        uint256 i = uint256(_word(recQ, 0)) & ((uint256(1) << depth) - 1);
        uint256 sum = _foldSum(recV, uint256(_word(recS, 1)) % P, i, r);
        uint256 target;
        if (last) {
            uint256 y = _pow(w0, i << (kappa * M));
            for (uint256 l = D; l > 0; --l) {
                target = addmod(mulmod(target, y, P), uint256(_word(recT, l - 1)) % P, P);
            }
        } else {
            target = uint256(_word(recT, i >> (depth - kappa))) % P;
        }
        return mulmod(k, target, P) == sum;
    }

    // ------------------------------------------------------------------ internals

    /// @dev The header must exist and be open, and msg.sender must hold a commitment to exactly this objection, made at
    /// least one block earlier and at most revealWindow blocks earlier.
    function _reveal(bytes32 id, uint8 gate, uint256 q, uint256 r, bytes32 salt) private view returns (Header storage hd) {
        hd = headers[id];
        Status s = hd.status;
        if (s == Status.None) revert UnknownHeader();
        if (s != Status.Open) revert AlreadySettled();
        uint256 cb = commitBlock[keccak256(abi.encode(id, gate, q, r, msg.sender, salt))];
        if (cb == 0) revert NoCommitment();
        if (block.number <= cb) revert RevealTooEarly();
        if (block.number > cb + revealWindow) revert RevealClosed();
    }

    function _win(Header storage hd, bytes32 id, uint8 gate, uint256 q, uint256 r) private {
        hd.status = Status.Refuted;
        emit Refuted(id, msg.sender, gate, q, r);
        uint256 half = bond / 2;
        credits[msg.sender] += half;
        burned += bond - half;
    }

    function _recordLength(uint256 j) private view returns (uint256) {
        uint256 M_ = M;
        if (j < M_) return 64;
        if (j == M_) return 32 * (D + 3);
        uint256 base = M_ + 1 + t;
        if (j < base) return 32;
        uint256 o = j - base;
        if ((o & 1) == 0) return 32 * k;
        return 32 * (n0 - kappa * (((o % (2 * M_)) >> 1) + 1));
    }

    function _paths(bytes32[] calldata paths, uint256 count) private view {
        if (paths.length != count * h) revert WrongPathLength();
    }

    function _open(bytes32 root, uint256 index, uint256 len, bytes calldata rec, bytes32[] calldata paths, uint256 slot)
        private view
    {
        if (rec.length != len) revert WrongRecordLength();
        uint256 depth = h;
        uint256 base = slot * depth;
        bytes32 node = _leaf(rec);
        for (uint256 lvl = 0; lvl < depth; ++lvl) {
            bytes32 sib = paths[base + lvl];
            node = ((index >> lvl) & 1) == 0 ? _node(node, sib) : _node(sib, node);
        }
        if (node != root) revert BadOpening();
    }

    function _leaf(bytes calldata rec) private pure returns (bytes32 out) {
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore8(ptr, 0x00)
            calldatacopy(add(ptr, 1), rec.offset, rec.length)
            out := keccak256(ptr, add(rec.length, 1))
        }
    }

    function _node(bytes32 left, bytes32 right) private pure returns (bytes32 out) {
        assembly ("memory-safe") {
            let ptr := mload(0x40)
            mstore8(ptr, 0x01)
            mstore(add(ptr, 1), left)
            mstore(add(ptr, 33), right)
            out := keccak256(ptr, 65)
        }
    }

    function _word(bytes calldata rec, uint256 index) private pure returns (bytes32 out) {
        if (32 * (index + 1) > rec.length) revert WrongRecordLength();
        assembly ("memory-safe") {
            out := calldataload(add(rec.offset, mul(index, 32)))
        }
    }

    function _foldSum(bytes calldata recV, uint256 alpha, uint256 i, uint256 r) private view returns (uint256 acc) {
        uint256 kap = kappa;
        uint256 nr = uint256(1) << (n0 - kap * r);
        uint256 u = mulmod(alpha, _pow(w0, (nr - i) << (kap * r)), P);
        uint256 zi = zetaInv;
        uint256 kk = k;
        for (uint256 j = 0; j < kk; ++j) {
            uint256 pw = u;
            uint256 inner = addmod(1, pw, P);
            for (uint256 s = 1; s < kap; ++s) {
                pw = mulmod(pw, pw, P);
                inner = mulmod(inner, addmod(1, pw, P), P);
            }
            acc = addmod(acc, mulmod(uint256(_word(recV, j)), inner, P), P);
            u = mulmod(u, zi, P);
        }
    }

    function _pow(uint256 base, uint256 e) private pure returns (uint256 result) {
        result = 1;
        base %= P;
        while (e != 0) {
            if ((e & 1) == 1) result = mulmod(result, base, P);
            base = mulmod(base, base, P);
            e >>= 1;
        }
    }
}
