# whitney-interval

A Lean 4 proof that the third constant in Whitney's inequality is the largest one.

Let `f` be a real continuous function on `[a, b]`. Whitney's inequality

    E_{n-1}(f) ≤ W_n ω_n(f)

says that `f` is close to a polynomial of degree at most `n - 1` if its `n`th
differences are small. Here `E_{n-1}(f)` is the error of the best uniform
approximation by such polynomials, `ω_n(f)` is the supremum of the absolute values
of the `n`th differences of `f` on `[a, b]`, and `W_n` is the least constant with
which the inequality holds for all `f`. It does not depend on the interval.

The following is proved for every positive integer `n ≠ 3`:

    W_n ≤ 0.642124 < 0.64256 < 0.6425601 ≤ W_3 ≤ 0.64357.

Hence `W_n = W_3` only for `n = 3`, and `E_{n-1}(f) ≤ 0.64357 ω_n(f)` for every
positive integer `n` and every real continuous function on a compact interval.

The definitions are in the library
[whitney-lean](https://github.com/alexeysolyanik/whitney-lean), which this
repository uses in version 0.2.0. A separate repository is used because the
numerical tables are large: the sources here take about 500 MB.

## The final statements

They are in `WhitneyWork/IntervalConclusion.lean`, in the namespace
`Whitney.Interval`. The decimals are written there as fractions.

| Lean | Meaning |
| --- | --- |
| `third` | `0.6425601 ≤ W_3 ≤ 0.64357` |
| `other` | `W_n ≤ 0.642124` for `n > 0`, `n ≠ 3` |
| `comparison` | `W_n ≤ 0.64256 < W_3 ≤ 0.64357` for the same `n` |
| `compact` | the same for the constants defined on any `[a, b]` with `a < b` |
| `strict`, `maximum`, `unique` | `W_n < W_3` for `n ≠ 3`, `W_n ≤ W_3`, and `W_n = W_3` only for `n = 3` |
| `finite_modulus` | the modulus of a continuous function on `[a, b]` is finite |
| `inequality` | `E_{n-1}(f) ≤ W_n ω_n(f)` |
| `uniform` | `E_{n-1}(f) ≤ 0.64357 ω_n(f)` |
| `except_three` | `E_{n-1}(f) ≤ 0.642124 ω_n(f)` for `n ≠ 3` |

The hypotheses are only `0 < n`, `n ≠ 3`, `a < b` and the continuity of `f`, where
they are needed. The constants and the moduli take values in `[0, ∞]`, so nothing
about their finiteness is assumed. In Lean the number `n` in `bestApprox n` is the
order, so the polynomials have degree less than `n`.

## How the proof is organized

All names below are in the namespace `Whitney`.

* **Orders 1 and 2.** `W_1 = 1/2` and `W_2 ≤ 1/2`: `whitneyConst_one` in
  `whitney-lean` and `Maximum.W_two_le`.
* **Order 3, from below.** `Maximum.Lower.sample_bound`. A table of 7910 integers has
  small third differences and a large fall. Averages of narrow peaks turn it into
  continuous functions.
* **Order 3, from above.** `Successive.Sums.Rounded.third_interval`. The error of the
  best approximation takes its largest absolute value at four points with alternating
  signs. The positions of the two inner points are divided into 6454 regions, and in
  each of them a sum of third differences gives the bound.
* **Orders 4 to 8.** `Maximum.small_upper`: `W_n ≤ 500/779`.
* **Orders from 9.** The function is replaced by its remainder after interpolation in
  the mean. Any two values of the remainder on the first unit interval of `[0, n]`
  differ by at most `1.2776` for `n < 25` and by at most `1.2841` for `n ≥ 25`
  (`Maximum.FirstCell`). The two ends are then joined by a polynomial of degree seven.
  For orders 9 to 103 the estimate of the differences is numerical, with one file or
  several files for each order. From order 104 it is analytic.
* **All orders together.** `Maximum.Flow.Short.bound103` and the final file.

`Successive.Sums.global_upper` is a second and shorter proof of a weaker bound,
`W_3 ≤ 0.644999823`.

All numerical comparisons are evaluated by the Lean kernel. The multipliers in the
tables were found by linear programming outside Lean, but Lean uses them only as
proposals and checks every inequality itself. `native_decide` is not used.

## The paper

The mathematics is described in

* A. Solyanik, *New bounds for the constants W_n in Whitney's inequality
  E_{n-1}(f) ≤ W_n ω_n(f) with formal verification in Lean 4* Zenodo, 2026,
  [doi:10.5281/zenodo.25814794](https://doi.org/10.5281/zenodo.25814794).

The proof in the paper and the proof in Lean are not the same for `n ≥ 9`. The paper
gives there `W_n ≤ 0.639` for `9 ≤ n ≤ 103`, `W_n ≤ 0.64205 + 0.08π²/n²` for
`104 ≤ n ≤ 249` and `W_n ≤ 311/500 + π²H_n/(12n)` for `n ≥ 250`, where
`H_n = 1 + 1/2 + … + 1/n`. **These three bounds are not proved in Lean.** Neither are
the bounds `0.642563702250512 < W_3 ≤ 0.643563680620671`, which come from programs in
exact rational arithmetic. The table of final statements above shows what is proved.

Several files, `IntervalReport.lean` among them, belong to an earlier way of treating
the orders from 17 to 103. They contain theorems with a hypothesis about a numerical
table. The final statements do not use these hypotheses.

## Checking

Install [elan](https://github.com/leanprover/elan) and run

    lake exe cache get
    lake build
    lake env lean AuditAll.lean
    ./audit.sh

`AuditAll.lean` prints the main statements and follows every declaration of the
library down to the axioms. `audit.sh` runs the 28 files in `tools/maximum`, which
print the axioms of 479 declarations one by one. The axioms are the standard ones:
`propext`, `Classical.choice` and `Quot.sound`.

The first build takes several hours. Some of the files with tables need about 7 GB of
memory each. On a computer with little memory limit the number of threads, for example
`LEAN_NUM_THREADS=2 lake build`. Build on a local disk, not in cloud storage.

The checks made so far are listed in [VERIFICATION.md](VERIFICATION.md).

The folder `tools/maximum/interval` contains the Python programs which wrote 1438 of
the source files. Their inputs are in the supplementary material of the paper. The
programs are not needed for checking the proof.

## References

* H. Whitney, *On functions with bounded nth differences*, J. Math. Pures Appl. (9) 36 (1957), 67–95.
* Bl. Sendov, *On a theorem of H. Whitney*, Dokl. Akad. Nauk SSSR 291 (1986), no. 6, 1296–1300 (in Russian).
* A. Solyanik, *All Whitney constants W_n are bounded by W_3, and W_3 < 2/3*,
  Zenodo (2026), [doi:10.5281/zenodo.25567195](https://doi.org/10.5281/zenodo.25567195).
* A. Solyanik, *A Lean 4 formalization of the bound 2/3 for the third Whitney constant*,
  Zenodo (2026), [doi:10.5281/zenodo.25697945](https://doi.org/10.5281/zenodo.25697945).

The Lean files were written with the help of large language models.
