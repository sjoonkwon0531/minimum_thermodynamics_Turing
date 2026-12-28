# Second implementation of the global certificate

Run from this directory with sh run.sh using the project's Python environment and GNU g++ with support for signed 128-bit integers and UBSan. It reads no tables, proof output or source code from the original implementation. For an isolated run copy this directory alone. Assertions must be enabled. Computation is deterministic. Compare stdout with verification/R13/independent.txt. The reported decimal perturbation slopes are displays. All sign tests use integers or rationals.

## Outer cover

The starting domain is (z,b,V) in [0.005,0.14] x [0,1]^2 at H=4.941. A box accounts for every value of L and signed orders consistent with the analytic inequalities. Units are 1e-11. Nonnegative scaled products and quotients round down in lo, up in hi. The integer square root is checked against the inequalities on consecutive squares. No rounding mode, numerical optimizer or interval library is required.

The direct return test uses s=Er/(j+r), taking E to be the cap. Parallel return implies j <= G(s). The reverse share s is at least the triangle return ratio if the latter exists. G decreases past its maximum. In current(), f is an upper endpoint, w a lower one. For fixed s in (0,E), G is increasing in f and decreasing in w. Test monotonicity on these same endpoints before replacing s by a lower bound. The complete triangle for exchange differs from the conversion by its first factor. L is bounded from above before the ratios. A ratio truncated to 26 remains a lower bound. The box has to be strictly oriented to use the triangle test.

In decide(), m and M denote the lower and upper g bounds, not reaction orders. The update of d accounts for excess signed conversion gain as explained in S3. In projected(), dl and du bound L0-b, S and T bound sigma0. For the cap interval [24,4.941^2], the upper bound on W1 uses 24. The last inequality excludes every network below or at 24 through projection at that cap. The program can stop improving d early. Failure to settle a box forces subdivision and eventually a nonzero exit.

| Leaf | Meaning |
|---|---|
| 1 | P exceeds twice the maximal current fraction |
| 2 | g cannot be supported by the two column bounds |
| 3 | inconsistent bounds on L |
| 4 | missing positive gross return on an oriented pair |
| 5 | conversion gain insufficient |
| 6 | neither first-column group reaches P/2 |
| 7 | order required exceeds two |
| 8 | uniform projection conditions verified, no inference of feasibility |

## Tight checks and negative controls

The second route to the minimum needs no near-critical sign test. The explicit tests are retained to audit the original proof. taylor.py computes centered power coefficients and bounds the sum of all possible negative terms. Box splits follow a weighted coefficient sum. Integer child maps preserve sign. The first coordinate test is restricted to z <= 1/15 at the wider original cap. The final test treats the simple-network inequality on one rectangle.

point.py uses the reciprocal transport root and a rational formula for u, rounds and rebalances the fluxes, and checks the contact equations. It computes the reverse substitution in Q[z]/(Z), two partial derivatives and the cycle types by modular factorization. It tests sensitivity by moving the conjectured exclusion to the other side of the root, splitting a passive channel and moving some signed order onto the second conversion. These are constructed controls. This is a separate implementation by the same research assistant, without external independent review.
