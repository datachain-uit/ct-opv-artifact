// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

/// @title VETO-STARK-W (E19): VetoStark for a WIDER AIR, W = 8 columns. A copy of VetoStark.sol (not modified); only
/// the width-dependent parts change: the AIR (4 MiMC-style lanes with the mix y_l = x_l + sum_j x_j and lane constant l,
/// x_l' = (y_l + k + l)^3, and 4 running sums a_l' = a_l + x_l; 24 constraints: 8 transition, 16 boundary; max degree
/// 3), the public inputs (12 words: in_0..3, out_0..3, acc_0..3), the OOD record (2W + 2 = 18 values + z + S_ood),
/// the DEEP gate (18 coefficients), and ppDigest also encodes W. Records, gates, game: as VetoStark.sol.
/// The VetoStark.sol description follows (read W = 2 there as W = 8, PUB 96 bytes as 384, OOD 256 bytes as 640).
/// @notice v4.1 (23/12/2026): commitments are kept per claim; the public inputs must be canonical (< p); deposits > 0.
/// v4 (23/12/2026): a batched demand skips records already demanded and refunds their deposits at once;
/// after a refutation each demander recovers all its demand deposits with one reclaim(id), and forfeit only refutes.
/// Otherwise the game is VetoV3's, unchanged in substance: commit-reveal objections (c = keccak256(abi.encode(id, uint8
/// gate, q, r, objector, salt)), revealed by the committer 1..revealWindow blocks later), pull payments (credits +
/// withdraw), the winner of a refutation credited bond/2 and bond - bond/2 burned (kept here, counted in `burned`), and
/// the batched data-availability game (demand / supply / forfeit / reclaim) with demands only until the ORIGINAL
/// deadline. What changes is the body and its gates: the body is the trace of verifying a STARK for the fixed AIR
/// below, and one function `reveal` takes every gate kind (the records a gate reads are given as bytes[]).
///
/// AIR (fixed by this contract): columns x, a; periodic round constants k(X) = K(X^(n/64)), K's 64 coefficients in
/// `RC`; transitions C1 = x(wX) - (x(X) + k(X))^3, C2 = a(wX) - a(X) - x(X) on rows 0..n-2; boundaries x(1) = input,
/// x(w^(n-1)) = output, a(1) = 0, a(w^(n-1)) = acc. statement = keccak256(input || output || acc).
///
/// Records (index: content, bytes), M >= 2, perQ = 2M + 3, base = 4 + M + t, depth_r = n0 - kappa (r + 1):
///   0 PUB input||output||acc 96 | 1 ST traceRoot||S_trace 64 | 2 SC compRoot||S_comp 64 |
///   3 OOD x(z)||a(z)||x(wz)||a(wz)||H0(z)||H1(z)||z||S_ood 256 | 3+r S[r] root_r||S_r 64 (1<=r<M) |
///   3+M FIN c_0..c_{D-1}||S_fin||W||S_q 32(D+3) | 4+M+q Q[q] I_q 32 |
///   base+perQ q + {0 TL 32kW, 1 TB 32 depth_0, 2 CL 32k NCHUNK, 3 CB 32 depth_0, 4 V[q][0] 32k,
///                  5+2(r-1) V[q][r] 32k, 6+2(r-1) B[q][r] 32 depth_r}
/// Gates (kind numbers): 1 PUB, 2 TTR, 3 TCO, 4 TOOD, 5 T(r), 6 FIN, 7 QI(q), 8 AIR, 9 TPATH(q), 10 CPATH(q),
/// 11 DEEP(q), 12 PATH(q,r), 13 FOLD(q,r); predicates and records read as in harness/stark/body.mjs. At most 5 records.
contract VetoStarkW {
    uint256 internal constant P = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001;
    uint256 internal constant SHIFT = 7;
    uint256 internal constant LANES = 4;
    uint256 internal constant W = 8;
    uint256 internal constant NTRANS = 8;
    uint256 internal constant NCONS = 24;
    uint256 internal constant NPUB = 12;
    uint256 internal constant NCHUNK = 2;
    uint256 internal constant NOOD = 18;
    uint256 internal constant PERIOD_LOG = 6;
    uint256 internal constant ZTRIES = 8;
    /// The 64 coefficients of the round-constant polynomial K (32-byte big-endian words, K_0 first).
    bytes internal constant RC = hex"2bbf0a36034e5467b1124a504cbb34521a72d1b42bafa01399cdbc94ce783733435508bc22ba3490a9d53634f93cfaa6851447756dd48feb2c5df25f8edbfe02535e64007e2ef853edc016d3b54863dc0772f74faecefee070cea8cb0bcb5ed4344a7230c1e1ab5e124663050f110ce9c5bb3977d8e705ea2a90718b3c41473f02a09e8f70a8a46d7672d535473826592a499f44cc196ebbc775c05e8c88268f03424595bb4cf55aedd9571d864bb9f742c70161c6a67ce01602aaf3885321256ba8dcee0ca5be788ac0c7815c3ef8d6b2edb407a7bc6deae53f7ad08859115f3a43a9492449348f6a54b43af3e71a0a077659204256df6760db8e2a162b6d580004aa95fb4e21d66ba9f075a3048fd59c0e243fa9fd9011343c40fe1fa3d9a43542d74f1de9a68db1458e258ca2a54407cef289fe2a897d2040abe52812c9991c972266c9199e1ea0317b6c7f41cca4b4e296ccab77b76ff97369986f8166645dfa39d8245b459f4521e5ef2a97efe1abf902db3072a95ee0cdaf6189c782606382f7b114f260b80313b8026c0cc2c3bbeb3cd8d983f69abed3533d49c9adf6319f7f4bd204d580607f6d3f1b6b157d2aa7c7e9740987d87f35fd85d02528451432a3ea9917db14905e4a18be47bf5eb1af629752b5497715c349e6183d9c3a17e8596a7c7a08de2bfec0c1670cc3c6c5d7afed3cb06b8122eea075cc162cf005c63a1ef064b2e331908bed5f79ee39e77031906e94767385f84fa387002c17079bbfd888f710a36fa76d7b44d31b6900ddd033c6971ac3052ea957f812498958dca55967e92e3f2d3a9ec5318ebd603bd998965c684020a04675cd9f8664960350e20670d4f44221a8dc63fadf83263a7672eaf3a198521788fb1aa5e839ee3d7a8db4f45fdf923b9738e682dc1e1ee9868d9bff6e5e46afd4f7b3b1ab44ce5373bfa43d353ded54963032cf74cfaa0438c8850eacdc721a3e238091252ac21aa0dea4e0eed94a31c0c9dcdc67322614b266e60a7ecd4312d24e5605c5d0ac2c4a233f00208e35e9f1dbe6dd80bfddafee928d2bd4e2a7a8fcea6352e5550f50cbbfd49244a4f005d7585788329b6dce5e8d9c667aa2dc9e9e378a10bd28ad06fb26e6511a7b3bb8eebf71800025a10255b546002934a54036a3681e68fa9f16f9fb23bd6ce4008eacf4521f4179b9758eaf54eb56f73453843e55d3c5014d5f6d3d839e34f3c0875a77e02c9b8fc92f3817e5dc884713be4f257faece30f13924c32b98bde6aeaee909ab95bd3f11dd66466ef8f69195a55a6fa85d2c2e1c21cae13f5fb633622908f76a62734f80de85b1601ef90a09803af9e9765478051fb1e1339f215356f9e25179bc0fc444157cda232521d731f21d24432d550f9806759d876054815d12bb8c839207723d7a416d39924b762f9a46910e25cd540a412dd47ef734df2afb15df94d051021d0df3e9740696198bee1b4829d5ce910514ad9ac29b6f3a30ba02c326a726014c512b313bf11ea8b9e122492b8effe05e249eeeb403c2299f0d24d1c13a2f091d01a6ee2a8987dc8f8165c3cdb8f2215f506e2cec47f3b0fca41572592eed279c8f42499eaac743d8d167e1ad97bba4cd5f12eba562fde51a66c526e9f9ed0bd508c07ba9492473fb5697c54a088f36df53d867025dd37f8f21e6321116543608601783a47efdeb9aa0c97f4ea0ec66a71cb62475e4ffda27917aaae1cf386142681892ded41c5010a23f26f39e7e7f052e6bd8055f39d8fb0dbc3144b007103377d35d9b9deacde86008d74b007b73c454442d25f82ef4b1c0ca54f6879a822b2fb0500f253720b6d982475c5e17ab886fc24a2e95d4576158f0741c7121e4ce542ff79c5410c5f4edb9ee6d112aac8800a725046f91ff5b0fdb2a40aa2efd20d0317fb8d72a8a7f10ee41655561e5c752b02d39979dd80c3bdba441dc03241dc99b766ba1eed54dd6d26bdf8fd3bc8e3f91ab7c75e30af436ea6eb2c7075602f194301da0202e51a98fed3572ec56553edc62b1fae571aa865965def546bccdd5f3ccd34e8c65df5a3ff49b2747ec554946ca703eac25eb9b270aa4662b3cbd8f76f014574ff3edd2292939efc72a0e499adc4560cf9d200c333cd7decbb6b92ba6909befea92d05a7d73375fd8e16e12fda509ffe24c7a60afc2117eba04ec9e7e4ce366dc9e071dfbc4f6ebcfcdcc528b254cc73648fb12af529c59896aa3dbd9dd3dcfa20c812bca8f796f6227544ed7d24e1e53dc26f068f50c0786c1256b26435a0573475fdf5469bd3a6c40512887fde506f1d260b7a70c492b821e0d8cade57ea23e5996e9284b9a35364aee43d50b204bf3e6eaf4935217ed2c4c74c36d7d7eb5ecf9380ef720840fdd687046c9e1c32b1abd5c2c92f360306e91ad96000e012df6683d1bdd7fca677df452459793691c1464d46a9f75533247093e82898fc999b6295189bdae8b5d5878f809613516b217f49a232e5e8f76b939d4750eb2d9f28bb38c0f39dcbfd14c71ba18c2428d78ebb9de4eb0815668f148885c20fb7adb00a51f36ea72b127e1b6e26d290147d56bd3e8df0f3ada6ce67906e6cadf90324b0383faa59b854ca390e1115c786e0f6274e3956053adb51897d0dcd780a17e94275e1e2601f94e9d7ebb168d2bd24f83422eece4848876c98569997ef4a1fc998426f7c326cd4d83732b50b21cda0556ea9a15bf69f5b5e2737162fb2cdf6146eba859192a9f246353751e678d32dfae446390d3263b9d83884b2c9b8ad46f6e28f5163f28ba916544c40d219b56d4b091b629d55564444d33d5acff77eb596c5a28c4c92500936fcaf23e9f99b3170b669e379f887ca10cd456bb54aead2fa0ca20f95081a81b5bc8da";

    // ------------------------------------------------------------ public parameters (one deployment, one set)
    uint256 public immutable logn;
    uint256 public immutable rateBits;
    uint256 public immutable n0;
    uint256 public immutable kappa;
    uint256 public immutable M;
    uint256 public immutable t;
    uint256 public immutable g;
    uint256 public immutable D;
    uint256 public immutable k;
    uint256 public immutable w0;
    uint256 public immutable omega;
    uint256 public immutable omegaLast;
    uint256 public immutable shiftInv;
    uint256 public immutable zeta;
    uint256 public immutable zetaInv;
    bytes32 public immutable ppDigest;
    uint256 public immutable perQ;
    uint256 public immutable base;
    uint256 public immutable m;
    uint256 public immutable h;
    // the game
    uint256 public immutable window;
    uint256 public immutable bond;
    uint256 public immutable responseWindow;
    uint256 public immutable demandBond;
    uint256 public immutable revealWindow;

    enum Status { None, Open, Accepted, Refuted }

    struct Header {
        bytes32 statement;
        bytes32 commitment;
        address prover;
        uint48 deadline;
        uint48 deadline0;
        Status status;
        uint16 openDemands;
        uint16 supplied;
    }

    mapping(bytes32 => Header) public headers;

    uint8 internal constant D_NONE = 0;
    uint8 internal constant D_OPEN = 1;
    uint8 internal constant D_SUPPLIED = 2;
    uint8 internal constant D_FORFEITED = 3;

    struct Demand {
        address demander;
        uint64 responseDeadline;
        uint8 state;
    }

    mapping(bytes32 => mapping(uint256 => Demand)) public demands;
    /// v4.1: commitments are kept per claim, so a commitment counts only for the claim whose deadline it met
    mapping(bytes32 => mapping(bytes32 => uint256)) public commitBlock;
    /// v4: demand deposits held for each demander of a claim (count of records)
    mapping(bytes32 => mapping(address => uint256)) public escrowed;
    mapping(address => uint256) public credits;
    uint256 public burned;

    uint8 internal constant G_PUB = 1;
    uint8 internal constant G_TTR = 2;
    uint8 internal constant G_TCO = 3;
    uint8 internal constant G_TOOD = 4;
    uint8 internal constant G_T = 5;
    uint8 internal constant G_FIN = 6;
    uint8 internal constant G_QI = 7;
    uint8 internal constant G_AIR = 8;
    uint8 internal constant G_TPATH = 9;
    uint8 internal constant G_CPATH = 10;
    uint8 internal constant G_DEEP = 11;
    uint8 internal constant G_PATH = 12;
    uint8 internal constant G_FOLD = 13;

    event Posted(bytes32 indexed id, address indexed prover, bytes32 statement, bytes32 commitment, uint64 deadline);
    event Refuted(bytes32 indexed id, address indexed objector, uint8 gate, uint256 q, uint256 r);
    event Accepted(bytes32 indexed id);
    event Committed(bytes32 indexed id, bytes32 indexed c, address indexed objector);
    event Demanded(bytes32 indexed id, uint256 indexed j, address indexed demander, uint64 responseDeadline);
    event Supplied(bytes32 indexed id, uint256 indexed j, bytes record);
    event Forfeited(bytes32 indexed id, uint256 indexed j, address indexed demander);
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
    error NothingDemanded();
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
    error UnknownGate();
    error WrongRecordCount();

    constructor(
        uint256 logn_, uint256 rateBits_, uint256 kappa_, uint256 M_, uint256 t_, uint256 g_,
        uint256 window_, uint256 bond_, uint256 responseWindow_, uint256 demandBond_, uint256 revealWindow_
    ) {
        if (logn_ < PERIOD_LOG || rateBits_ == 0 || logn_ + rateBits_ > 32) revert BadParameters();
        if (kappa_ == 0 || M_ < 2 || kappa_ * M_ > logn_) revert BadParameters();
        if (t_ == 0 || t_ > type(uint32).max || g_ > 255) revert BadParameters();
        if (window_ == 0 || window_ > type(uint32).max) revert BadParameters();
        if (bond_ == 0 || demandBond_ == 0) revert BadParameters();               // v4.1
        if (responseWindow_ == 0 || responseWindow_ > type(uint32).max) revert BadParameters();
        if (revealWindow_ == 0 || revealWindow_ > type(uint32).max) revert BadParameters();
        uint256 n0_ = logn_ + rateBits_;
        uint256 w0_ = _pow(7, (P - 1) >> n0_);
        uint256 D_ = uint256(1) << (logn_ - kappa_ * M_);
        uint256 k_ = uint256(1) << kappa_;
        logn = logn_; rateBits = rateBits_; n0 = n0_; kappa = kappa_; M = M_; t = t_; g = g_; D = D_; k = k_; w0 = w0_;
        uint256 omega_ = _pow(w0_, uint256(1) << rateBits_);
        omega = omega_;
        omegaLast = _pow(omega_, (uint256(1) << logn_) - 1);
        shiftInv = _pow(SHIFT, P - 2);
        zeta = _pow(w0_, uint256(1) << (n0_ - kappa_));
        zetaInv = _pow(w0_, (uint256(1) << n0_) - (uint256(1) << (n0_ - kappa_)));
        ppDigest = keccak256(abi.encode(P, w0_, SHIFT, logn_, rateBits_, kappa_, M_, t_, g_, D_, keccak256(RC), W));
        window = window_; bond = bond_; responseWindow = responseWindow_; demandBond = demandBond_; revealWindow = revealWindow_;
        uint256 perQ_ = 2 * M_ + 3;
        uint256 base_ = 4 + M_ + t_;
        uint256 m_ = base_ + t_ * perQ_;
        if (m_ > type(uint16).max) revert BadParameters();
        perQ = perQ_; base = base_; m = m_;
        uint256 h_ = 0;
        while ((uint256(1) << h_) < m_) ++h_;
        h = h_;
    }

    // ------------------------------------------------------------------ the optimistic path (as VetoV3)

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

    function withdraw() external {
        uint256 amount = credits[msg.sender];
        if (amount == 0) revert NothingToWithdraw();
        credits[msg.sender] = 0;
        emit Withdrawn(msg.sender, amount);
        (bool ok, ) = payable(msg.sender).call{value: amount}("");
        if (!ok) revert TransferFailed();
    }

    // ------------------------------------------------------------------ data availability (as VetoV3)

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
        uint256 fresh = 0;
        for (uint256 i = 0; i < n; ++i) {
            uint256 j = js[i];
            if (j >= mm) revert IndexOutOfRange();
            Demand storage dm = ds[j];
            if (dm.state != D_NONE) continue;                    // v4: a record already demanded is skipped
            dm.demander = msg.sender;
            dm.responseDeadline = rd;
            dm.state = D_OPEN;
            ++fresh;
            emit Demanded(id, j, msg.sender, rd);
        }
        if (fresh == 0) revert NothingDemanded();
        hd.openDemands += uint16(fresh);
        escrowed[id][msg.sender] += fresh;
        if (fresh < n) credits[msg.sender] += (n - fresh) * demandBond;   // v4: bonds of skipped records come back
    }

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
            if (st != D_OPEN) revert NoOpenDemand();
            if (block.number > dm.responseDeadline) revert ResponseClosed();
            if (paths[i].length != hh) revert WrongPathLength();
            _open(c, j, _recLen(j), records[i], paths[i], 0);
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

    function forfeit(bytes32 id, uint256 j) external {
        Header storage hd = headers[id];
        Status s = hd.status;
        if (s == Status.None) revert UnknownHeader();
        if (s != Status.Open) revert AlreadySettled();             // v4: deposits come back through reclaim
        Demand storage dm = demands[id][j];
        if (dm.state != D_OPEN) revert NoOpenDemand();
        if (block.number <= dm.responseDeadline) revert ResponseOpen();
        address demander = dm.demander;
        dm.state = D_FORFEITED;
        hd.openDemands -= 1;
        hd.status = Status.Refuted;
        emit Forfeited(id, j, demander);
        uint256 half = bond / 2;
        credits[demander] += half;
        burned += bond - half;
    }

    /// @notice v4: after a refutation, a demander recovers every demand deposit it holds in the claim, in one call.
    function reclaim(bytes32 id) external {
        if (headers[id].status != Status.Refuted) revert NotRefuted();
        uint256 n = escrowed[id][msg.sender];
        if (n == 0) revert NothingToReclaim();
        escrowed[id][msg.sender] = 0;
        emit Reclaimed(id, msg.sender, n);
        credits[msg.sender] += n * demandBond;
    }

    // ------------------------------------------------------------------ commit-reveal (as VetoV3)

    function commitObjection(bytes32 id, bytes32 c) external {
        Header storage hd = headers[id];
        Status s = hd.status;
        if (s == Status.None) revert UnknownHeader();
        if (s != Status.Open) revert AlreadySettled();
        if (block.number > hd.deadline) revert WindowClosed();
        if (commitBlock[id][c] != 0) revert AlreadyCommitted();
        commitBlock[id][c] = block.number;
        emit Committed(id, c, msg.sender);
    }

    /// @notice Reveal a committed objection: gate kind `gate`, indices (q, r) (unused indices must be 0), the records
    /// the gate reads in the order of `_plan`, their paths against C (h siblings each, bottom-up, concatenated), salt.
    /// Order of checks: commitment, gate kind, index ranges, record count, path length, each record's length and
    /// opening, the gate. A false gate refutes the header.
    function reveal(bytes32 id, uint8 gate, uint256 q, uint256 r, bytes[] calldata recs, bytes32[] calldata paths, bytes32 salt)
        external
    {
        Header storage hd = _reveal(id, gate, q, r, salt);
        uint256[5] memory idx;
        uint256[5] memory len;
        uint256 cnt = _plan(gate, q, r, idx, len);
        if (recs.length != cnt) revert WrongRecordCount();
        if (paths.length != cnt * h) revert WrongPathLength();
        bytes32 c = hd.commitment;
        for (uint256 a = 0; a < cnt; ++a) _open(c, idx[a], len[a], recs[a], paths, a);
        if (_holds(gate, q, r, hd.statement, recs)) revert GateHolds();
        _win(hd, id, gate, q, r);
    }

    // ------------------------------------------------------------------ the gates

    /// @dev The records a gate reads (index, length); reverts UnknownGate / IndexOutOfRange.
    function _plan(uint8 gate, uint256 q, uint256 r, uint256[5] memory idx, uint256[5] memory len) private view returns (uint256) {
        uint256 M_ = M;
        if (gate == 0 || gate > G_FOLD) revert UnknownGate();
        bool perQuery = gate == G_QI || gate >= G_TPATH;
        if (perQuery) { if (q >= t) revert IndexOutOfRange(); } else if (q != 0) revert IndexOutOfRange();
        if (gate == G_T || gate == G_PATH) { if (r == 0 || r >= M_) revert IndexOutOfRange(); }
        else if (gate == G_FOLD) { if (r >= M_) revert IndexOutOfRange(); }
        else if (r != 0) revert IndexOutOfRange();
        uint256 lenOod = 32 * (NOOD + 2);
        uint256 lenFin = 32 * (D + 3);
        if (gate == G_PUB) { idx[0] = 0; len[0] = 32 * NPUB; return 1; }
        if (gate == G_TTR) { idx[0] = 1; len[0] = 64; return 1; }
        if (gate == G_TCO) { idx[0] = 1; len[0] = 64; idx[1] = 2; len[1] = 64; return 2; }
        if (gate == G_TOOD) { idx[0] = 2; len[0] = 64; idx[1] = 3; len[1] = lenOod; return 2; }
        if (gate == G_T) {
            if (r == 1) { idx[0] = 3; len[0] = lenOod; } else { idx[0] = 2 + r; len[0] = 64; }
            idx[1] = 3 + r; len[1] = 64; return 2;
        }
        if (gate == G_FIN) { idx[0] = 2 + M_; len[0] = 64; idx[1] = 3 + M_; len[1] = lenFin; return 2; }
        if (gate == G_AIR) { idx[0] = 0; len[0] = 32 * NPUB; idx[1] = 1; len[1] = 64; idx[2] = 3; len[2] = lenOod; return 3; }
        idx[0] = 4 + M_ + q; len[0] = 32;                                   // Q[q] (QI reads it second)
        if (gate == G_QI) { idx[1] = idx[0]; len[1] = 32; idx[0] = 3 + M_; len[0] = lenFin; return 2; }
        uint256 qb = base + perQ * q;
        uint256 d0 = n0 - kappa;
        uint256 kk = k;
        if (gate == G_TPATH) { idx[1] = qb; len[1] = 32 * kk * W; idx[2] = qb + 1; len[2] = 32 * d0; idx[3] = 1; len[3] = 64; return 4; }
        if (gate == G_CPATH) { idx[1] = qb + 2; len[1] = 32 * kk * NCHUNK; idx[2] = qb + 3; len[2] = 32 * d0; idx[3] = 2; len[3] = 64; return 4; }
        if (gate == G_DEEP) {
            idx[1] = qb; len[1] = 32 * kk * W; idx[2] = qb + 2; len[2] = 32 * kk * NCHUNK;
            idx[3] = qb + 4; len[3] = 32 * kk; idx[4] = 3; len[4] = lenOod; return 5;
        }
        uint256 iv = r == 0 ? qb + 4 : qb + 5 + 2 * (r - 1);
        if (gate == G_PATH) { idx[1] = iv; len[1] = 32 * kk; idx[2] = iv + 1; len[2] = 32 * (n0 - kappa * (r + 1)); idx[3] = 3 + r; len[3] = 64; return 4; }
        // G_FOLD
        idx[1] = iv; len[1] = 32 * kk;
        if (r == 0) { idx[2] = 3; len[2] = lenOod; } else { idx[2] = 3 + r; len[2] = 64; }
        if (r == M_ - 1) { idx[3] = 3 + M_; len[3] = lenFin; } else { idx[3] = qb + 5 + 2 * r; len[3] = 32 * kk; }
        return 4;
    }

    function _holds(uint8 gate, uint256 q, uint256 r, bytes32 statement, bytes[] calldata recs) private view returns (bool) {
        if (gate == G_PUB) return keccak256(recs[0]) == statement && _canonical(recs[0]);   // v4.1: public inputs < p
        if (gate == G_TTR) return _word(recs[0], 1) == keccak256(abi.encodePacked(ppDigest, statement, _word(recs[0], 0)));
        if (gate == G_TCO) return _word(recs[1], 1) == keccak256(abi.encodePacked(_word(recs[0], 1), _word(recs[1], 0)));
        if (gate == G_TOOD) return _toodHolds(recs[0], recs[1]);
        if (gate == G_T) return _word(recs[1], 1) == keccak256(abi.encodePacked(_word(recs[0], r == 1 ? NOOD + 1 : 1), _word(recs[1], 0)));
        if (gate == G_FIN) return _finHolds(recs[0], recs[1]);
        if (gate == G_QI) {
            uint256 want = uint256(keccak256(abi.encodePacked(_word(recs[0], D + 2), uint64(q)))) & ((uint256(1) << (n0 - kappa)) - 1);
            return uint256(_word(recs[1], 0)) == want;
        }
        if (gate == G_AIR) return _airHolds(recs[0], recs[1], recs[2]);
        if (gate == G_TPATH || gate == G_CPATH) return _pathHolds(recs[0], recs[1], recs[2], _word(recs[3], 0), n0 - kappa);
        if (gate == G_DEEP) return _deepHolds(recs);
        if (gate == G_PATH) return _pathHolds(recs[0], recs[1], recs[2], _word(recs[3], 0), n0 - kappa * (r + 1));
        return _foldHolds(r, recs);
    }

    /// @dev v4.1: every word of a record is a canonical field element (< p).
    function _canonical(bytes calldata rec) private pure returns (bool) {
        for (uint256 i = 0; i < rec.length >> 5; ++i) if (uint256(_word(rec, i)) >= P) return false;
        return true;
    }

    function _toodHolds(bytes calldata sc, bytes calldata ood) private view returns (bool) {
        bytes32 sComp = _word(sc, 1);
        uint256 z;
        bool found;
        uint256 lg = logn;
        uint256 nn = n0;
        uint256 si = shiftInv;
        for (uint256 c = 0; c < ZTRIES; ++c) {
            z = uint256(keccak256(abi.encodePacked(sComp, uint64(c)))) % P;
            if (_pow2k(z, lg) == 1) continue;
            if (_pow2k(mulmod(z, si, P), nn) == 1) continue;
            found = true;
            break;
        }
        if (!found) return false;
        if (uint256(_word(ood, NOOD)) != z) return false;
        return _word(ood, NOOD + 1) == keccak256(abi.encodePacked(sComp, ood[0:32 * NOOD]));
    }

    function _finHolds(bytes calldata recS, bytes calldata recFin) private view returns (bool) {
        uint256 d = D;
        bytes32 sFin = _word(recFin, d);
        bytes32 sQ = _word(recFin, d + 2);
        return sFin == keccak256(abi.encodePacked(_word(recS, 1), recFin[0:32 * d]))
            && sQ == keccak256(abi.encodePacked(sFin, _word(recFin, d + 1)))
            && (uint256(sQ) >> (256 - g)) == 0;
    }

    /// @dev The AIR at z, multiplied through by (z^n - 1)(z - 1)(z - w^(n-1)): with al_j = ch(S_trace, j),
    /// tr = sum of al_j C_j over the 8 transition constraints, a1 / ag = sum of al_j B_j over the boundary constraints at
    /// 1 / at w^(n-1): tr (z-g)^2 (z-1) + a1 (z^n-1)(z-g) + ag (z^n-1)(z-1) == (H0 + z^n H1)(z^n-1)(z-1)(z-g).
    function _airHolds(bytes calldata pub, bytes calldata st, bytes calldata ood) private view returns (bool) {
        uint256[NOOD + 1] memory ov;                              // the NOOD OOD values, then z
        for (uint256 j = 0; j <= NOOD; ++j) ov[j] = uint256(_word(ood, j)) % P;
        uint256[NPUB] memory pv;
        for (uint256 j = 0; j < NPUB; ++j) pv[j] = uint256(_word(pub, j)) % P;
        uint256[NCONS] memory al;
        bytes32 sT = _word(st, 1);
        for (uint256 j = 0; j < NCONS; ++j) al[j] = _ch(sT, j);
        return _airCheck(ov, pv, al);
    }

    function _airCheck(uint256[NOOD + 1] memory ov, uint256[NPUB] memory pv, uint256[NCONS] memory al)
        private view returns (bool)
    {
        uint256 z = ov[NOOD];
        uint256 zn = _pow2k(z, logn);
        uint256[3] memory acc;                                    // tr, a1, ag
        {
            uint256 sk = _rc(_pow2k(z, logn - PERIOD_LOG));      // k(z) + sum_j x_j(z)
            for (uint256 l = 0; l < LANES; ++l) sk = addmod(sk, ov[l], P);
            for (uint256 l = 0; l < LANES; ++l) _airLane(ov, pv, al, l, sk, acc);
        }
        uint256 zm1 = addmod(z, P - 1, P);
        uint256 zg = addmod(z, P - omegaLast, P);
        uint256 znm1 = addmod(zn, P - 1, P);
        uint256 lhs = mulmod(mulmod(acc[0], mulmod(zg, zg, P), P), zm1, P);
        lhs = addmod(lhs, mulmod(mulmod(acc[1], znm1, P), zg, P), P);
        lhs = addmod(lhs, mulmod(mulmod(acc[2], znm1, P), zm1, P), P);
        uint256 hz = addmod(ov[2 * W], mulmod(zn, ov[2 * W + 1], P), P);
        return lhs == mulmod(mulmod(mulmod(hz, znm1, P), zm1, P), zg, P);
    }

    /// @dev Lane l's six constraints at z, weighted by their al_j, added into acc = (tr, a1, ag). sk = sum_j x_j(z) + k(z).
    function _airLane(
        uint256[NOOD + 1] memory ov, uint256[NPUB] memory pv, uint256[NCONS] memory al, uint256 l, uint256 sk,
        uint256[3] memory acc
    ) private pure {
        uint256 xl = ov[l];
        uint256 a = ov[LANES + l];
        uint256 u = addmod(addmod(xl, sk, P), l, P);
        acc[0] = addmod(acc[0], mulmod(al[l], addmod(ov[W + l], P - mulmod(mulmod(u, u, P), u, P), P), P), P);
        acc[0] = addmod(acc[0], mulmod(al[LANES + l], addmod(addmod(ov[W + LANES + l], P - a, P), P - xl, P), P), P);
        uint256 jb = NTRANS + 4 * l;
        acc[1] = addmod(acc[1], addmod(mulmod(al[jb], addmod(xl, P - pv[l], P), P), mulmod(al[jb + 2], a, P), P), P);
        acc[2] = addmod(acc[2], addmod(mulmod(al[jb + 1], addmod(xl, P - pv[LANES + l], P), P),
            mulmod(al[jb + 3], addmod(a, P - pv[2 * LANES + l], P), P), P), P);
    }

    function _ch(bytes32 s, uint256 j) private pure returns (uint256) {
        return uint256(keccak256(abi.encodePacked(s, uint64(j)))) % P;
    }

    /// @dev K(y) by Horner over the 64 coefficients in RC.
    function _rc(uint256 y) private pure returns (uint256 acc) {
        bytes memory rc = RC;
        for (uint256 l = 64; l > 0; --l) {
            uint256 cl;
            assembly ("memory-safe") { cl := mload(add(rc, mul(l, 32))) }
            acc = addmod(mulmod(acc, y, P), cl, P);
        }
    }

    function _pathHolds(bytes calldata recQ, bytes calldata leaf, bytes calldata sib, bytes32 root, uint256 depth)
        private pure returns (bool)
    {
        uint256 i = uint256(_word(recQ, 0)) & ((uint256(1) << depth) - 1);
        bytes32 node = _leaf(leaf);
        for (uint256 lvl = 0; lvl < depth; ++lvl) {
            bytes32 s = _word(sib, lvl);
            node = ((i >> lvl) & 1) == 0 ? _node(node, s) : _node(s, node);
        }
        return node == root;
    }

    /// @dev DEEP(q), multiplied through by (x - z)(x - wz). gm[0..NOOD) the DEEP coefficients, ov[0..NOOD) the OOD
    /// values (T_c(z) for c < W, T_c(wz) for c < W, H_0(z), H_1(z)).
    function _deepHolds(bytes[] calldata recs) private view returns (bool) {
        bytes calldata ood = recs[4];
        uint256[NOOD] memory gm;
        uint256[NOOD] memory ov;
        bytes32 sOod = _word(ood, NOOD + 1);
        for (uint256 j = 0; j < NOOD; ++j) {
            gm[j] = uint256(keccak256(abi.encodePacked(sOod, uint64(j)))) % P;
            ov[j] = uint256(_word(ood, j)) % P;
        }
        uint256 z = uint256(_word(ood, NOOD)) % P;
        uint256 wz = mulmod(omega, z, P);
        uint256 i = uint256(_word(recs[0], 0)) & ((uint256(1) << (n0 - kappa)) - 1);
        uint256 x = mulmod(SHIFT, _pow(w0, i), P);
        uint256 kk = k;
        uint256 ze = zeta;
        for (uint256 j = 0; j < kk; ++j) {
            if (!_deepPoint(recs[1], recs[2], recs[3], j, x, z, wz, gm, ov)) return false;
            x = mulmod(x, ze, P);
        }
        return true;
    }

    function _deepPoint(
        bytes calldata tl, bytes calldata cl, bytes calldata v0, uint256 j, uint256 x, uint256 z, uint256 wz,
        uint256[NOOD] memory gm, uint256[NOOD] memory ov
    ) private pure returns (bool) {
        uint256 a = addmod(
            mulmod(gm[2 * W], addmod(uint256(_word(cl, j * NCHUNK)) % P, P - ov[2 * W], P), P),
            mulmod(gm[2 * W + 1], addmod(uint256(_word(cl, j * NCHUNK + 1)) % P, P - ov[2 * W + 1], P), P), P);
        uint256 b;
        for (uint256 c = 0; c < W; ++c) {
            uint256 tc = uint256(_word(tl, j * W + c)) % P;
            a = addmod(a, mulmod(gm[c], addmod(tc, P - ov[c], P), P), P);
            b = addmod(b, mulmod(gm[W + c], addmod(tc, P - ov[W + c], P), P), P);
        }
        uint256 xz = addmod(x, P - z, P);
        uint256 xwz = addmod(x, P - wz, P);
        uint256 lhs = mulmod(mulmod(uint256(_word(v0, j)) % P, xz, P), xwz, P);
        return lhs == addmod(mulmod(a, xwz, P), mulmod(b, xz, P), P);
    }

    function _foldHolds(uint256 r, bytes[] calldata recs) private view returns (bool) {
        uint256 i = uint256(_word(recs[0], 0)) & ((uint256(1) << (n0 - kappa * (r + 1))) - 1);
        uint256 lhs = mulmod(k, _foldTarget(r, i, recs[3]), P);
        return lhs == _foldSum(recs[1], _foldU(_foldAlpha(r, recs[2]), i, r));
    }

    /// @dev alpha_0 = ch(S_ood, 6) from the OOD record; alpha_r = S_r mod p from S[r].
    function _foldAlpha(uint256 r, bytes calldata rec) private pure returns (uint256) {
        if (r == 0) return uint256(keccak256(abi.encodePacked(_word(rec, NOOD + 1), uint64(NOOD)))) % P;
        return uint256(_word(rec, 1)) % P;
    }

    /// @dev The word i >> depth_{r+1} of V[q][r+1], or the final polynomial at s_M w_M^i for r = M-1.
    function _foldTarget(uint256 r, uint256 i, bytes calldata rec) private view returns (uint256 target) {
        uint256 kap = kappa;
        if (r == M - 1) {
            uint256 km = kap * M;
            uint256 y = mulmod(_pow(SHIFT, uint256(1) << km), _pow(w0, i << km), P);
            for (uint256 l = D; l > 0; --l) target = addmod(mulmod(target, y, P), uint256(_word(rec, l - 1)) % P, P);
        } else {
            target = uint256(_word(rec, i >> (n0 - kap * (r + 2)))) % P;
        }
    }

    /// @dev u = alpha_r * x^-1 for x = s_r w_r^i: alpha * w0^((N_r - i) k^r) * shiftInv^(k^r).
    function _foldU(uint256 alpha, uint256 i, uint256 r) private view returns (uint256) {
        uint256 kr = kappa * r;
        uint256 nr = uint256(1) << (n0 - kr);
        return mulmod(mulmod(alpha, _pow(w0, (nr - i) << kr), P), _pow(shiftInv, uint256(1) << kr), P);
    }

    /// @dev sum_j v_j * sum_{l<k} (u zeta^-j)^l, the inner sum as prod_{s<kappa} (1 + w^(2^s)).
    function _foldSum(bytes calldata recV, uint256 u) private view returns (uint256 acc) {
        uint256 zi = zetaInv;
        uint256 kap = kappa;
        uint256 kk = recV.length >> 5;
        for (uint256 j = 0; j < kk; ++j) {
            acc = addmod(acc, mulmod(uint256(_word(recV, j)), _geom(u, kap), P), P);
            u = mulmod(u, zi, P);
        }
    }

    function _geom(uint256 u, uint256 kap) private pure returns (uint256 inner) {
        inner = addmod(1, u, P);
        for (uint256 s = 1; s < kap; ++s) {
            u = mulmod(u, u, P);
            inner = mulmod(inner, addmod(1, u, P), P);
        }
    }

    // ------------------------------------------------------------------ internals

    function _reveal(bytes32 id, uint8 gate, uint256 q, uint256 r, bytes32 salt) private view returns (Header storage hd) {
        hd = headers[id];
        Status s = hd.status;
        if (s == Status.None) revert UnknownHeader();
        if (s != Status.Open) revert AlreadySettled();
        uint256 cb = commitBlock[id][keccak256(abi.encode(id, gate, q, r, msg.sender, salt))];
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

    function _recLen(uint256 j) private view returns (uint256) {
        if (j == 0) return 32 * NPUB;
        if (j < 3) return 64;
        if (j == 3) return 32 * (NOOD + 2);
        uint256 M_ = M;
        if (j < 3 + M_) return 64;
        if (j == 3 + M_) return 32 * (D + 3);
        uint256 b = base;
        if (j < b) return 32;
        uint256 s = (j - b) % perQ;
        if (s == 0) return 32 * k * W;
        if (s == 1 || s == 3) return 32 * (n0 - kappa);
        if (s == 2) return 32 * k * NCHUNK;
        if (s == 4) return 32 * k;
        if (((s - 5) & 1) == 0) return 32 * k;
        return 32 * (n0 - kappa * (((s - 5) >> 1) + 2));
    }

    function _open(bytes32 root, uint256 index, uint256 len, bytes calldata rec, bytes32[] calldata paths, uint256 slot)
        private view
    {
        if (rec.length != len) revert WrongRecordLength();
        uint256 depth = h;
        uint256 b = slot * depth;
        bytes32 node = _leaf(rec);
        for (uint256 lvl = 0; lvl < depth; ++lvl) {
            bytes32 sib = paths[b + lvl];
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

    function _pow2k(uint256 x, uint256 e) private pure returns (uint256) {
        for (uint256 i = 0; i < e; ++i) x = mulmod(x, x, P);
        return x;
    }

    function _pow(uint256 b, uint256 e) private pure returns (uint256 result) {
        result = 1;
        b %= P;
        while (e != 0) {
            if ((e & 1) == 1) result = mulmod(result, b, P);
            b = mulmod(b, b, P);
            e >>= 1;
        }
    }
}
