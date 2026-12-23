//! Timing: json-schema-check's method (its `bench/src/timing.rs`, after
//! smalti-json's), with the engines interleaved sample by sample.
//!
//! A cell is one distinct pattern on one engine. Its unit is one pass of
//! `is_match` over the pattern's strings (or one compilation of the
//! pattern). One *sample* runs the unit `reps` times between two `Instant`
//! reads, `reps` chosen per cell so that a sample lasts about the target;
//! the time per call in that sample is the sample's time over `reps` times
//! the strings. After `warmup` rounds that are discarded, `samples` rounds
//! are kept; each round takes one sample of every engine of the pattern, the
//! first engine moving one place each round, so that drift, and whatever
//! the engine before leaves in the caches, falls on every engine alike.
//!
//! A row reports the median of its samples, with p10, p90, best and mean,
//! and a `dist` line: smalti-json's histogram of each sample over the best,
//! in the bins [1,1.02) [1.02,1.05) [1.05,1.1) [1.1,1.2) [1.2,1.5)
//! [1.5,inf).

/// The knobs of a process (recorded in its header; a session is compared
/// only with sessions of the same knobs).
#[derive(Clone, Copy, Debug)]
pub struct Knobs {
    pub samples: usize,
    pub warmup: usize,
    /// About how long one sample runs, in nanoseconds.
    pub target_ns: u128,
}

impl Default for Knobs {
    fn default() -> Self {
        Knobs {
            samples: 15,
            warmup: 2,
            target_ns: 1_000_000,
        }
    }
}

pub struct Stats {
    pub reps: usize,
    /// ns per call, one per kept sample, in run order.
    pub times: Vec<f64>,
}

const DIST_BIN_EDGES: [f64; 5] = [1.02, 1.05, 1.10, 1.20, 1.50];

impl Stats {
    /// `reps=.. n=.. med=.. p10=.. p90=.. best=.. mean=..` in ns per call,
    /// two decimals, then the dist line.
    pub fn summary(&self) -> (String, String) {
        let mut s = self.times.clone();
        s.sort_by(f64::total_cmp);
        let n = s.len();
        if n == 0 {
            return ("n=0".into(), "-".into());
        }
        let at = |q: f64| s[((q * (n - 1) as f64).floor() as usize).min(n - 1)];
        let best = s[0];
        let mean = s.iter().sum::<f64>() / n as f64;
        let mut counts = [0u32; 6];
        for &t in &s {
            let r = t / best;
            let bin = DIST_BIN_EDGES
                .iter()
                .position(|&e| r < e)
                .unwrap_or(DIST_BIN_EDGES.len());
            counts[bin] += 1;
        }
        let line = format!(
            "reps={} n={} med={:.2} p10={:.2} p90={:.2} best={:.2} mean={:.2}",
            self.reps,
            n,
            s[n / 2],
            at(0.10),
            at(0.90),
            best,
            mean
        );
        let dist = format!(
            "{}/{}/{}/{}/{}/{}",
            counts[0], counts[1], counts[2], counts[3], counts[4], counts[5]
        );
        (line, dist)
    }
}

/// How many units fill about the target: one unit timed, then a probe of
/// up to 4,096 units (json-schema-check's calibration). `one(reps)` runs
/// `reps` units and returns their nanoseconds.
pub fn calibrate(target_ns: u128, mut one: impl FnMut(usize) -> u128) -> usize {
    let first = one(1).max(1);
    let guess = (target_ns / first).clamp(1, 1 << 24) as usize;
    let probe = guess.clamp(1, 1 << 12);
    let per = (one(probe) / probe as u128).max(1);
    (target_ns / per).clamp(1, 1 << 26) as usize
}

/// Times `k` cells interleaved: `sample(e, reps)` takes one sample of
/// cell `e` and returns its nanoseconds; `calls(e)` is how many calls one
/// unit of cell `e` makes (its strings, or 1 for compilation). Returns
/// each cell's stats, in ns per call.
pub fn interleaved(
    knobs: Knobs,
    k: usize,
    calls: impl Fn(usize) -> usize,
    mut sample: impl FnMut(usize, usize) -> u128,
) -> Vec<Stats> {
    let reps: Vec<usize> = (0..k)
        .map(|e| calibrate(knobs.target_ns, |r| sample(e, r)))
        .collect();
    let mut out: Vec<Stats> = reps
        .iter()
        .map(|&r| Stats {
            reps: r,
            times: Vec::with_capacity(knobs.samples),
        })
        .collect();
    for round in 0..knobs.warmup + knobs.samples {
        for j in 0..k {
            let e = (round + j) % k;
            let dt = sample(e, reps[e]);
            if round >= knobs.warmup {
                let per = dt as f64 / (reps[e] * calls(e).max(1)) as f64;
                out[e].times.push(per);
            }
        }
    }
    out
}
