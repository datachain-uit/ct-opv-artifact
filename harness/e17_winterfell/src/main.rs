// E17: serialized proof sizes of a production-format STARK (winterfell 0.13.1) for the same computation as VetoStark
// (E16): a MiMC-style chain x' = (x + k)^3 with periodic round constants (period 64) and a running sum a' = a + x,
// 2 columns, transition constraints on rows 0..n-2, boundary x_0 = input, x_{n-1} = output, a_0 = 0, a_{n-1} = acc.
//
// Usage: e17_winterfell <logn list, comma> <field list: f64q,f64c,f128> <reps_verify> [remainders comma] [only_label]
// Prints one line per configuration: "row,<csv>" (header "header,<csv>"), then "e17_done 1".
use std::time::Instant;

use sha3::Digest as _;
use winterfell::{
    crypto::{hashers::Sha3_256, DefaultRandomCoin, ElementHasher, MerkleTree},
    math::{fields::f128::BaseElement as F128, fields::f64::BaseElement as F64, FieldElement, StarkField, ToElements},
    matrix::ColMatrix,
    verify, AcceptableOptions, Air, AirContext, Assertion, AuxRandElements, BatchingMethod, CompositionPoly,
    CompositionPolyTrace, ConstraintCompositionCoefficients, DefaultConstraintCommitment, DefaultConstraintEvaluator,
    DefaultTraceLde, EvaluationFrame, FieldExtension, PartitionOptions, Proof, ProofOptions, Prover, StarkDomain,
    Trace, TraceInfo, TracePolyTable, TraceTable, TransitionConstraintDegree,
};
use winterfell::math::ExtensibleField;
use winterfell::crypto::Hasher;

const PERIOD: usize = 64;

// c_s = first 8 bytes (big-endian) of SHA3-256("veto-stark/mimc-rc" || uint64_be(s)), reduced into the field.
fn round_constants<B: StarkField>() -> Vec<B> {
    (0..PERIOD as u64)
        .map(|s| {
            let mut h = sha3::Sha3_256::new();
            h.update(b"veto-stark/mimc-rc");
            h.update(s.to_be_bytes());
            let d = h.finalize();
            let v = u64::from_be_bytes(d[0..8].try_into().unwrap());
            let lo = B::from((v & 0xffff_ffff) as u32);
            let hi = B::from((v >> 32) as u32);
            hi * B::from(1u32 << 16) * B::from(1u32 << 16) + lo
        })
        .collect()
}

#[derive(Clone)]
pub struct Pub<B: StarkField> {
    input: B,
    output: B,
    acc: B,
}
impl<B: StarkField> ToElements<B> for Pub<B> {
    fn to_elements(&self) -> Vec<B> {
        vec![self.input, self.output, self.acc]
    }
}

pub struct ChainAir<B: StarkField> {
    context: AirContext<B>,
    p: Pub<B>,
}

impl<B: StarkField + ExtensibleField<2> + ExtensibleField<3> + 'static> Air for ChainAir<B> {
    type BaseField = B;
    type PublicInputs = Pub<B>;

    fn new(trace_info: TraceInfo, p: Pub<B>, options: ProofOptions) -> Self {
        assert_eq!(2, trace_info.width());
        let degrees = vec![
            TransitionConstraintDegree::with_cycles(3, vec![PERIOD]),
            TransitionConstraintDegree::new(1),
        ];
        ChainAir { context: AirContext::new(trace_info, degrees, 4, options), p }
    }
    fn context(&self) -> &AirContext<B> {
        &self.context
    }
    fn evaluate_transition<E: FieldElement + From<B>>(&self, frame: &EvaluationFrame<E>, periodic: &[E], result: &mut [E]) {
        let c = frame.current();
        let n = frame.next();
        let t = c[0] + periodic[0];
        result[0] = n[0] - t * t * t;
        result[1] = n[1] - c[1] - c[0];
    }
    fn get_assertions(&self) -> Vec<Assertion<B>> {
        let last = self.trace_length() - 1;
        vec![
            Assertion::single(0, 0, self.p.input),
            Assertion::single(0, last, self.p.output),
            Assertion::single(1, 0, B::ZERO),
            Assertion::single(1, last, self.p.acc),
        ]
    }
    fn get_periodic_column_values(&self) -> Vec<Vec<B>> {
        vec![round_constants::<B>()]
    }
}

fn build_trace<B: StarkField>(n: usize, input: B) -> TraceTable<B> {
    let rc = round_constants::<B>();
    let mut trace = TraceTable::new(2, n);
    trace.fill(
        |s| {
            s[0] = input;
            s[1] = B::ZERO;
        },
        |i, s| {
            let x = s[0];
            let t = x + rc[i % PERIOD];
            s[0] = t * t * t;
            s[1] += x;
        },
    );
    trace
}

pub struct ChainProver<B: StarkField> {
    options: ProofOptions,
    _b: core::marker::PhantomData<B>,
}

impl<B: StarkField + ExtensibleField<2> + ExtensibleField<3> + 'static> Prover for ChainProver<B>
where
    Sha3_256<B>: ElementHasher<BaseField = B>,
{
    type BaseField = B;
    type Air = ChainAir<B>;
    type Trace = TraceTable<B>;
    type HashFn = Sha3_256<B>;
    type VC = MerkleTree<Self::HashFn>;
    type RandomCoin = DefaultRandomCoin<Self::HashFn>;
    type TraceLde<E: FieldElement<BaseField = B>> = DefaultTraceLde<E, Self::HashFn, Self::VC>;
    type ConstraintCommitment<E: FieldElement<BaseField = B>> = DefaultConstraintCommitment<E, Self::HashFn, Self::VC>;
    type ConstraintEvaluator<'a, E: FieldElement<BaseField = B>> = DefaultConstraintEvaluator<'a, Self::Air, E>;

    fn get_pub_inputs(&self, trace: &Self::Trace) -> Pub<B> {
        let last = trace.length() - 1;
        Pub { input: trace.get(0, 0), output: trace.get(0, last), acc: trace.get(1, last) }
    }
    fn options(&self) -> &ProofOptions {
        &self.options
    }
    fn new_trace_lde<E: FieldElement<BaseField = B>>(
        &self,
        trace_info: &TraceInfo,
        main_trace: &ColMatrix<B>,
        domain: &StarkDomain<B>,
        partition_option: PartitionOptions,
    ) -> (Self::TraceLde<E>, TracePolyTable<E>) {
        DefaultTraceLde::new(trace_info, main_trace, domain, partition_option)
    }
    fn build_constraint_commitment<E: FieldElement<BaseField = B>>(
        &self,
        composition_poly_trace: CompositionPolyTrace<E>,
        num_constraint_composition_columns: usize,
        domain: &StarkDomain<B>,
        partition_options: PartitionOptions,
    ) -> (Self::ConstraintCommitment<E>, CompositionPoly<E>) {
        DefaultConstraintCommitment::new(composition_poly_trace, num_constraint_composition_columns, domain, partition_options)
    }
    fn new_evaluator<'a, E: FieldElement<BaseField = B>>(
        &self,
        air: &'a Self::Air,
        aux_rand_elements: Option<AuxRandElements<E>>,
        composition_coefficients: ConstraintCompositionCoefficients<E>,
    ) -> Self::ConstraintEvaluator<'a, E> {
        DefaultConstraintEvaluator::new(air, aux_rand_elements, composition_coefficients)
    }
}

fn ser_len<T: winter_utils::Serializable>(x: &T) -> usize {
    x.to_bytes().len()
}

struct Cfg {
    label: String,
    blowup: usize,
    t: usize,
    g: u32,
}

fn run_one<B>(field: &str, ext: FieldExtension, logn: usize, c: &Cfg, fold: usize, rem: usize, reps: usize)
where
    B: StarkField + ExtensibleField<2> + ExtensibleField<3> + 'static,
    Sha3_256<B>: ElementHasher<BaseField = B>,
{
    type H<B> = Sha3_256<B>;
    let n = 1usize << logn;
    let opts = ProofOptions::new(c.t, c.blowup, c.g, ext, fold, rem, BatchingMethod::Linear, BatchingMethod::Linear);
    let input = B::from(3u32);
    let t0 = Instant::now();
    let trace = build_trace::<B>(n, input);
    let trace_ms = t0.elapsed().as_secs_f64() * 1e3;
    let prover = ChainProver::<B> { options: opts.clone(), _b: core::marker::PhantomData };
    let pubi = prover.get_pub_inputs(&trace);
    let t1 = Instant::now();
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| prover.prove(trace)));
    let prove_ms = t1.elapsed().as_secs_f64() * 1e3;
    let base = format!("{field},{logn},{},{},{},{},{fold},{rem}", c.label, c.blowup, c.t, c.g);
    let proof = match res {
        Ok(Ok(p)) => p,
        Ok(Err(e)) => {
            println!("row,{base},prove_error,,,,,,,,,,,,,,,,,,,\"{e:?}\"");
            return;
        }
        Err(_) => {
            println!("row,{base},prove_panic,,,,,,,,,,,,,,,,,,,");
            return;
        }
    };
    let bytes = proof.to_bytes();
    let zeros = bytes.iter().filter(|&&b| b == 0).count();
    let total = bytes.len();
    let nonzero = total - zeros;
    let conj = proof.conjectured_security::<H<B>>().bits();
    let prov = proof.proven_security::<H<B>>();
    let (udr, ldr) = (prov.udr_bits(), prov.ldr_bits());
    let uq = proof.num_unique_queries;
    let tq: usize = proof.trace_queries.iter().map(ser_len).sum();
    let cq = ser_len(&proof.constraint_queries);
    let fri = ser_len(&proof.fri_proof);
    let ood = ser_len(&proof.ood_frame);
    let com = ser_len(&proof.commitments);
    // verification from the deserialized bytes, median of reps
    let mut vms = Vec::new();
    let mut ok = true;
    for _ in 0..reps {
        let p2 = Proof::from_bytes(&bytes).expect("deserialize");
        let tv = Instant::now();
        let r = verify::<ChainAir<B>, H<B>, DefaultRandomCoin<H<B>>, MerkleTree<H<B>>>(
            p2,
            pubi.clone(),
            &AcceptableOptions::OptionSet(vec![opts.clone()]),
        );
        vms.push(tv.elapsed().as_secs_f64() * 1e3);
        if r.is_err() {
            ok = false;
            eprintln!("verify error {base}: {:?}", r.err());
        }
    }
    vms.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let vmed = vms[vms.len() / 2];
    let std_cd = 16 * nonzero + 4 * zeros;
    let f7623 = 21000 + 40 * nonzero + 10 * zeros;
    let f7976 = 21000 + 64 * total;
    let lim = 1usize << 24;
    let johnson = (c.t as f64) * (c.blowup as f64).log2() / 2.0 + c.g as f64;
    let cap = (c.t as f64) * (c.blowup as f64).log2() + c.g as f64;
    println!(
        "row,{base},{},{total},{zeros},{nonzero},{trace_ms:.1},{prove_ms:.1},{vmed:.3},{std_cd},{f7623},{f7976},{},{},{},{johnson},{cap},{conj},{udr},{ldr},{uq},{com},{tq},{cq},{ood},{fri}",
        if ok { "ok" } else { "verify_failed" },
        (std_cd > lim) as u8,
        (f7623 > lim) as u8,
        (f7976 > lim) as u8
    );
}

fn conj_bits(field_bits: u32, ext_deg: u32, blowup: usize, t: usize, g: u32) -> u32 {
    // the library's ConjecturedSecurity::compute (winter-air 0.13.1 proof/security.rs), collision resistance 128
    let field_security = field_bits * ext_deg;
    let mut q = (blowup.ilog2()) * t as u32;
    if q >= 80 {
        q += g;
    }
    std::cmp::min(std::cmp::min(field_security, q) - 1, 128)
}

fn cfgs(field_bits: u32, ext_deg: u32) -> Vec<Cfg> {
    let mut v = vec![
        Cfg { label: "J100".into(), blowup: 4, t: 80, g: 20 },
        Cfg { label: "J100".into(), blowup: 8, t: 56, g: 16 },
        Cfg { label: "WFmimc".into(), blowup: 8, t: 28, g: 16 },
    ];
    for target in [96u32, 100, 128] {
        for blowup in [4usize, 8] {
            let g = 16;
            match (1..=255).find(|&t| conj_bits(field_bits, ext_deg, blowup, t, g) >= target) {
                Some(t) => v.push(Cfg { label: format!("C{target}"), blowup, t, g }),
                None => println!("note,C{target} blowup {blowup} unreachable: field security {}x{} caps conjectured bits at {}", field_bits, ext_deg, field_bits * ext_deg - 1),
            }
        }
    }
    v
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let logns: Vec<usize> = a[1].split(',').map(|s| s.parse().unwrap()).collect();
    let fields: Vec<String> = a[2].split(',').map(String::from).collect();
    let reps: usize = a[3].parse().unwrap();
    let rems: Vec<usize> = a.get(4).map(|s| s.split(',').map(|x| x.parse().unwrap()).collect()).unwrap_or(vec![31]);
    let folds = [4usize, 8, 16];
    println!("header,field,logn,set,blowup,t,g,fold,rem_max_deg,status,proof_bytes,zero_bytes,nonzero_bytes,trace_ms,prove_ms,verify_ms_median,std_calldata_gas,eip7623_floor,eip7976_floor,std_over_2p24,eip7623_over_2p24,eip7976_over_2p24,johnson_bits,capacity_bits,lib_conjectured_bits,lib_proven_udr_bits,lib_proven_ldr_bits,unique_queries,bytes_commitments,bytes_trace_queries,bytes_constraint_queries,bytes_ood,bytes_fri");
    println!("== winterfell 0.13.1, hash Sha3_256 (FIPS SHA3-256, winter-crypto), MerkleTree vector commitment, batching Linear/Linear, threads {}", std::thread::available_parallelism().map(|x| x.get()).unwrap_or(0));
    for &logn in &logns {
        for f in &fields {
            let (bits, deg, ext) = match f.as_str() {
                "f64q" => (64, 2, FieldExtension::Quadratic),
                "f64c" => (64, 3, FieldExtension::Cubic),
                "f128" => (128, 1, FieldExtension::None),
                _ => panic!("field {f}"),
            };
            for c in cfgs(bits, deg) {
                for &fold in &folds {
                    for &rem in &rems {
                        match f.as_str() {
                            "f128" => run_one::<F128>(f, ext, logn, &c, fold, rem, reps),
                            _ => run_one::<F64>(f, ext, logn, &c, fold, rem, reps),
                        }
                    }
                }
            }
        }
    }
    let _ = <Sha3_256<F64> as Hasher>::COLLISION_RESISTANCE;
    println!("e17_done 1");
}
