# A per-cell false-alarm bound from two effective look counts

Author dIHlHIb. The text, proofs and programs were written and checked with extensive AI assistance. **No human has reviewed this work.**

## Limits first

* This is a noise-only calculation for a single comparison `X > t Z`. It gives no guarantee about detection performance or the false-alarm rate of a whole scan. It does not cover target leakage, interference, clutter edges or order-statistic detectors.
* The test and reference totals must be **independent weighted sums of independent mean-one exponentials**, with nonnegative weights and the same positive mean. One application uses independent test and reference vectors of zero-mean **proper** complex Gaussian samples and quadratic power sums. Correlation within either vector is allowed.
* Both lower bounds on effective looks must hold for the true distributions. Estimates alone do not guarantee them. The theorem requires a **positive** gain with the strict inequality below. It makes no claim of optimality at smaller gains.
* Priority is provisional. The search did not cover every related paper in full.

## What is guaranteed?

Let `X` be the total test power across `K` channels or pulses and `Z` the average of the reference power totals. Scale both means to `K`. The weights `a` and `w` have lengths `K` and `n`. In the Gaussian model they are covariance eigenvalues after incorporating the averaging and scaling. A unitary change of coordinates gives independent exponential powers in the positive modes.

The effective number of looks is squared mean divided by variance. For integers `K >= 2`, `n >= 1`, and real `1 <= L <= K`, `1 <= B <= n`, assume

    sum a_i = sum w_j = K,    sum a_i² <= K²/L,    sum w_j² <= K²/B.

Set `c = sqrt((K/L-1)/(K-1))` and `A = 1+(K-1)c`. For `t > 0` with

    tK/(A + tK/B) > K+2+sqrt(K+2),

the **largest possible false-alarm probability** occurs at `(A,1-c,...,1-c)` on the test side. On the reference side `P = ceil(B)` entries are positive. One is `d = (K/P)(1-sqrt((P-1)(P/B-1)))`, the other `P-1` are equal to `(K-d)/(P-1)`, and any remaining entries are zero. Integral `B` gives equal positive entries.

For a target probability `0 < p < 1`, solve for the gain at which **this pair** has tail `p`. If that root meets the strict condition, it is the smallest safe gain over the entire class. A more constrained covariance model may allow a smaller gain. [Proof and small-gain counterexample](PROOF.md)

## Cost of matching only the first two moments

Take `K=4`, `L=3` and 128 equal reference weights (`B=128`). The shortcut replaces the test sum by a Gamma variable of shape 3 and scale `4/3`. This matches the moments of the worst test vector `(2,2/3,2/3,2/3)` and underestimates its tail at the two gains below.

| Target | Shortcut gain (nearest) | Worst rate / target | Safe gain (upward) | Cost |
|---:|---:|---:|---:|---:|
| 1e-4 | 4.865087 | 2.9 | 5.431591 | 0.48 dB |
| 1e-6 | 6.820990 | 7.9 | 7.975073 | 0.68 dB |

Rate ratios use the unrounded shortcut root. Cost is `10 log10(safe root / shortcut root)`. The gain condition holds at both shortcut roots too.

## Getting a reference bound

For `N` equally weighted, independent reference cells of equal mean power, each with at least `L'` effective looks, use `B = N L'` by adding variances. For correlated cells in the proper Gaussian model, a sufficient covariance structure is a **separable joint covariance** `C ⊗ S`, where `C` is the cell correlation matrix and `S` the common within-cell covariance with at least `L'` looks. Traces and squared eigenvalue sums multiply, giving

    B = L' N² / sum_{i,j} |C_ij|².

Equal cell correlation matrices for the individual channels alone do not imply separability. For example, take two cells `(U,V)` and `(V,U)` with independent standard proper complex Gaussian `U,V`. Each channel has identity correlation across cells. Both cells have exactly the same total power, so averaging leaves only two looks.

For a periodic Hann example assume two mutually uncorrelated strips of 16 bins each, with within-strip unit diagonal, correlations `-2/3` at lag one, `1/6` at lag two, and zero beyond. These are the normalized Fourier coefficients of the squared window, proportional to `3-4 cos(x)+cos(2x)`, for white input and no wraparound between the specified lags. Assume separability and an independent test. With `L'=3`, the squared Frobenius norm of `C` is `2(16 + 2(15·4/9 + 14·1/36))`. Thus `B=13824/271`. For `K=4`, `L=3` the two-bound gains rounded up are **5.784402** at 1e-4 and **8.740605** at 1e-6.

## Three close precedents

* [Bakirov, The Extrema of the Distribution Function for the Ratio of Quadratic Forms in Gaussian Variables](https://doi.org/10.1137/1140058) studies a ratio with equal nonzero expectations. The two separate variance limits here restrict that optimization further.
* [Roosta-Khorasani and Székely, Schur properties of convolutions of gamma random variables](https://doi.org/10.1007/s00184-015-0537-9) compare gamma sums using majorization. Here the threshold is itself a random sum.
* [Hallman, Extremal bounds for Gaussian trace estimation](https://arxiv.org/abs/2411.15454) treats spectral constraints on a quadratic form, including an indefinite case. The ratio event here can also be written as the sign of an indefinite form, but its positive and negative parts have separate sums and separate square bounds.

I found no statement of this two-bound optimum in the sources checked.

## Reproduce the numbers

    python3 check.py
    python3 check.py gain 4 3 128 1e-6
    python3 check.py gain 4 3 13824/271 1e-4

The gain arguments are `K L B p`. The program assumes enough reference modes for `ceil(B)`. It uses standard-library integer and rational arithmetic to enclose the radicals and the tail. Two independent sequences of exponential stages race to finish. Conditioning on which current stage finishes first gives a recurrence with positive coefficients, so directed rounding gives bounds even at repeated weights. The gain command certifies a bracket one millionth wide, checks the strict inequality at its lower end, and prints the upper end. It can refuse near a boundary or if the arithmetic cannot separate the tail from the target. The dB display uses floating point.

The default run also checks the small-gain reversal and compares rational perturbations for `K=2..5`. Finite checks cannot establish the continuous optimum.

## Lean verification

Run `nice -n 10 sh check.sh` with Lean 4.19.0 and Std. The proof is partial. It uses the ordered arithmetic of nonnegative scalars, expressed as explicit hypotheses so that the algebra also applies to nonnegative reals.

* [Signs.lean](Signs.lean) proves the weighted tangent inequality, the tilted lower bound and propagation through log-convex moments. For Hᵢ = uⁱGᵢ, `gainSigns` and `strictCutoff` give kHᵢ < Hᵢ₊₁ and 2kHᵢ₊₁ < k(k−1)Hᵢ + Hᵢ₊₂. These give the slope sign for k ≥ 1 and curvature sign for k ≥ 2 at the corresponding indices. The initial tilted-mean law and log-convexity from Cauchy–Schwarz are hypotheses. Here b = K/B, x = ut and p(w) = xw/(1+xw).
* [Moves.lean](Moves.lean) constructs the pair and triple replacements, verifies the first two moments and proves strict product improvement in the required direction. It uses order density and the positive quadratic-root theorem as outside scalar facts. `testExtremum` and `referenceExtremum` combine the constructions with [Core.lean](Core.lean) under maximality and the respective strict probability comparisons for replacements.
* [Shape.lean](Shape.lean) derives the equations for A and c and proves P−1 < B ≤ P from the active reference constraint. The gap between the repeated reference weight and the minimum is determined on the nonnegative branch. These are equations with denominators cleared.

The probability law, differentiation and inversion of the Laplace transforms, integration of the kernel signs to prove the strict comparisons, endpoint continuity, compactness, and the smallest-safe-gain argument remain paper proofs. The finite algebra does not prove the global maximum on its own.

Code is MIT licensed. Text is CC BY 4.0. See [LICENSE](LICENSE).
