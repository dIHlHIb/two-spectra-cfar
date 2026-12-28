# Which two spectra give the largest tail?

Author dIHlHIb. Written and checked with extensive AI assistance. No human has reviewed this work.

## Statement

Let `K >= 2` and `n >= 1` be integers. Let `1 <= L <= K` and `1 <= B <= n` be real. Take mutually independent mean-one exponentials and put

    X = sum_{i=1}^K a_i E_i,       Z = sum_{j=1}^n w_j F_j.

Allow zero weights, require all weights to be nonnegative, and impose

    sum a_i = sum w_j = K,      sum a_i² <= K²/L,      sum w_j² <= K²/B.

Write

    c = sqrt((K/L - 1)/(K-1)),       A = 1 + (K-1)c,
    eta = tK/(A + tK/B).

**Theorem.** For `t > 0` satisfying `eta > K+2+sqrt(K+2)`, the maximum of
`Pr(X > tZ)` is attained at the following pair, up to permutation.

* The test vector is `(A, 1-c, ..., 1-c)`.
* The reference vector has `P = ceil(B)` positive entries. One is
  `d = (K/P)(1 - sqrt((P-1)(P/B - 1)))`. The other `P-1` are
  `(K-d)/(P-1)`. All remaining entries are zero.

Here `B > eta`, so `P >= 2`. If `B` is integral the positive entries are equal.

For this fixed pair the tail is continuous and strictly decreasing on positive gains, from 1 to 0. Indeed, `Z > 0` almost surely, and the density of `X` is positive throughout the positive half-line. Condition on `Z` and use dominated convergence. Thus if its root at level `0 < p < 1` passes the displayed test, it is the smallest gain safe for the full class. The same pair violates the limit at **every** smaller positive gain, even outside the theorem's range.

## 1. Signs at the random threshold

For any test weight `x`, Cauchy gives `x² + (K-x)²/(K-1) <= K²/L`, hence
`(x-1)² <= (K-1)(K/L-1)` and `x <= A`.

Drop zero terms. The density of a sum of `h >= 1` independent exponentials of means `0 < s_i <= A` is a positive mixture of kernels
`y^(h-1) exp(-uy)` on `y > 0`. In the convolution set `y_i = y r_i`,
`r_i >= 0`, `sum r_i = 1`. The Jacobian gives `y^(h-1)`, the constant factor is `product (1/s_i)`, and `u = sum r_i/s_i >= 1/A`. For fixed means the mixing measure is finite and the rates are bounded. We can differentiate the kernels and average the derivatives, by exponential decay and boundedness near zero.

Let `T` be `tZ`, possibly with independent copies of some of its summands added. For `u >= 1/A` put `G_i = E[T^i exp(-uT)]` for integers `i >= 0`. Cauchy gives `G_i² <= G_{i-1} G_{i+1}` for `i >= 1`. Thus

    u G_i/G_{i-1} >= u G_1/G_0
                   >= sum_j ut w_j/(1 + ut w_j)
                   >= utK/(1 + ut sum_j w_j²/K)
                   >= eta.

Under exponential weighting, each original term has mean `tw_j/(1+utw_j)` and the added terms contribute nonnegatively. The next inequality is Jensen for `1/(1+utx)` with weights `w_j/K`. The last uses the reference constraint and monotonicity in `u`.

For `f(y) = y^k exp(-uy)` the following hold.

* For `1 <= k <= K+1`, `E f'(T) = k G_{k-1} - u G_k < 0`. For `k = 0` it is `-u G_0 < 0`.
* For `2 <= k <= K+2` put `v = u G_{k-1}/G_{k-2} >= eta`. Then

      E f''(T) = k(k-1)G_{k-2} - 2ku G_{k-1} + u² G_k
               >= G_{k-2} ((v-k)² - k) > 0.

  Here `G_k G_{k-2} >= G_{k-1}²` and `v > k+sqrt(k)`. For `k = 1` the expectation is `u(uG_1 - 2G_0) > 0`, and for `k = 0` it is `u²G_0 > 0`.

Consequently the expected slope is negative for densities of up to `K+2` test terms, and the expected second derivative is positive for up to `K+3`. Copies are allowed.

## 2. Varying two or three entries

Vary the product `e_j` of a selected pair (`j=2`) at fixed sum, or of a selected triple (`j=3`) at fixed sum and sum of squares. The latter fixes the second elementary symmetric function because `2e_2 = e_1² - sum x_i²`.

In the interior of the moves below the selected entries are distinct and positive. They vary smoothly as simple roots. For the sum on the changed side the selected Laplace factors give

    1 / (1 + s e_1 + ... + s^j e_j).

Differentiating the transform in `e_j` gives `-s^j` times the transform of the enlarged sum, obtained by adding an independent copy of each selected term. Call this sum `U` when changing `X`, and `V` when changing `Z`.

Here is the inversion detail. Locally the positive means stay bounded above and away from zero, with any unselected zeros omitted. The convolution formula above bounds the density and its parameter derivative by a polynomial times a decaying exponential, so differentiation under the integrals is valid. An enlarged density has at least `2j` positive terms, hence its derivatives through order `j-1` vanish at zero. They also vanish at infinity. By the transform rule for derivatives and uniqueness, the original density's parameter derivative is **minus the j-th spatial derivative** of the enlarged density.

Integrating from `tZ` to infinity gives `E f_U^(j-1)(tZ)` on the test side. On the reference side integrate `-f_V^(j)(z) Pr(X > tz)` over positive `z`. Integrate by parts `j` times, using the same boundary facts and the bounded right derivatives of the test survival function. Its first derivative in `z` is `-t f_X(tz)`. This yields `(-1)^j t^j E f_X^(j-1)(tV)`.

| Product varied | Test derivative | Reference derivative |
|---|---|---|
| `e_2` | `E f_U'(tZ) < 0` | `t² E f_X'(tV) < 0` |
| `e_3` | `E f_U''(tZ) > 0` | `-t³ E f_X''(tV) < 0` |

The signs follow from Section 1 throughout each feasible move. At an endpoint with repeated or zero entries we use **continuity of the probability**. Couple the sums using the same exponentials. The indicators converge almost surely since `Pr(X = tZ) = 0`. Strict monotonicity in the open interval and continuity up to its endpoints give strict improvement over a nonzero move. No endpoint derivative is required.

## 3. Shape of every maximizer

A maximum exists by compactness and continuity. Both square constraints bind. If one were slack, that vector could not have only one positive entry, since that gives square sum `K²`. From two positive entries `x <= y` transfer a small amount from `x` to `y`. This strictly lowers their product while remaining feasible, even starting at equality. Section 2 gives an improvement.

On the test side suppose there are three entries `x < y <= z`, allowing `x = 0`. Put `R(s) = (s-x)(s-y)(s-z)`. For any sufficiently small `g > 0`, `R(s)-g` has two roots in `(x,y)` and one above `z`. Indeed its values at `x,y,z` are negative and at the midpoint of `(x,y)` positive. These roots preserve the first two symmetric functions and increase the product by `g`. This improves the tail, a contradiction. Thus after removing a largest entry all others are equal. The sum and square sum give exactly the stated test vector, also for `K=2`.

On the reference side consider only the positive support. If `0 < x <= y < z`, use `R(s)+g` with `0 < g < min(xyz,-R((y+z)/2))`. Its roots lie one in `(0,x)` and two in `(y,z)`. The product decreases, again improving the tail. Thus after removing a smallest positive entry the remaining positive entries are equal.

With `P` positives the smallest `d` satisfies

    0 < d <= K/P,       d² + (K-d)²/(P-1) = K²/B.

Here `P >= B > 1` by Cauchy. Solving on this branch gives the stated formula and `d > 0` forces `B > P-1`. This fixes `P = ceil(B)` and completes the proof.

### An alternative construction checked in Lean

The geometric part of the triple move also has a quadratic proof. Smooth two entries x and y = x+a+b to m and q with m+q = x+y and mq = xy+ab, where a,b are positive. Leave m fixed. Spread q and the third entry w to u,v with u+v = q+w and uv = qw−ab. The sum of the three pairwise products is unchanged, hence so is the sum of squares. The change in the triple product is ab(w−m).

On the test side smooth the two smaller entries, setting m = x+b, q = x+a. Then w ≥ y. On the reference side smooth the two larger entries, setting m = x+a, q = x+b, choosing a smaller than the positive third entry w ≤ x. In both cases the two entries to spread have smaller value l ≥ a and difference d ≥ b. Transfer s from the smaller to the larger, with s(d+s) = ab. The positive root is strictly below a. This gives the replacements in `Spectra.improvements` and keeps all coordinates nonnegative. The analytic comparison of tail probabilities is still needed.

## 4. A small gain

The sufficient condition cannot simply be dropped. With `K=4`, `L=3`, 128 equal reference weights and `t=1`, the test vector `(4/3,4/3,4/3,0)` beats `(2,2/3,2/3,2/3)`. The check computes both tails.
