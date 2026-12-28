# A Sharp Affinity Bound for Stationary Turing Instabilities

The current archive extends the original formalization. Lean 4.33.0 with Mathlib v4.33.0 checked all 36 declarations listed in Check.lean. The axiom report is in axioms.txt. The verification used the Lean executable with the pinned dependencies and a local Mathlib cache. The public Lake workflow below is provided for other machines.

## Additional declarations

| File | Declaration | Scope |
|---|---|---|
| FiniteMode | response_turnover | Quantitative row estimate including the incoming flux factor, from the chemical graph |
| FiniteMode | finite_mode_bound | First inequality of Eq. (7), for any nonnegative chi whose product with each active catalyst turnover is bounded by the corresponding diffusion term. Taking a common force bound gives the uniform version. |
| FiniteMode | neutral_kernel | Kernel identity for a product when the first factor is injective |
| Wavelength | damped_row | Absolute-value estimate given the row identity and range bound |
| Wavelength | wavelength_feedback | Feedback inequality at a maximizing catalyst |
| Wavelength | wavelength_determinant | Determinant factorization, sign above K=1 and transverse slope given the coefficient relation and root ordering |

The explicit choice of parameters, the limiting argument at fixed chi, the refined weighted test in Sec. S2, and the numerical computations are outside these new declarations. The older proof of chemical_response remains as a separate route to the strict result. Its assertion controls each component by the original range. The range after adding diffusion can be larger than the original range.

## How to check

    lake exe cache get      # precompiled Mathlib
    lake build
    lake env lean Check.lean


## What is proved

| Paper | Lean | File |
|---|---|---|
| Response bound of Owen, Gingrich, and Horowitz, `abs(r_ie) <= tanh(F_e/4)` | `Net.response_bound` | Response |
| Theorem 1 at K > 0, with loops of reactions only and any number of connected components | `chemical_minimum_drive`, `chemical_onset_weighted` | Chemical |
| Bound for the affinity of a single driven reaction, for any number of species | `fuel_bound`, `Net.cycleForce_driven` | Chemical |
| Proof of Theorem 1, Step 1 (response without diffusion) | `Net.exists_response`, `Net.comp_conn`, `Net.pair_bound` | Chemical |
| Proof of Theorem 1, Step 2 (response with diffusion; without the explicit factor lambda/(lambda + d)) | `chemical_response` | Chemical |
| Weaker form of Theorem 1 with the path force | `minimum_drive`, `onset_bound` | Onset |
| Eq. for the perturbed rate | `flux_derivative` | Onset |
| Interactions drop out at the onset | `interactions_drop_out` | Onset |
| Lemma 1 | `total_variation` | Routes |
| Theorem 2 | `Conversions2.one_exchanged` | OneExchanged |
| Theorem 2, condition on the curve R = 0 only | `Conversions2.one_exchanged_at_zeros` | OneExchanged |
| Correlation inequality (int uv <= 0) | `Diffusion.correlation` | Diffusion |
| Theorem 3 | `Conversions.both_exchanged` | BothExchanged |
| Theorem 3 for finitely many compartments | `Conversions.both_exchanged_compartments` | BothExchanged |
| Lemma 2, with the reduction of Step 3 | `ratio_of_means` | Contrast |
| Theorem 4, given a_B(max a_A) <= a_B(min a_A) | `Conversions.contrast_of_order` | ContrastBound |
| Theorem 4 (b) | `Conversions.contrast_bound` | ContrastBound |
| Corollary (i), (ii) | `Conversions.contrast_corollary` | ContrastBound |
| Theorem 5 (orders in an interval of any sign) | `SignedConversions.closed_system_width` | OrderWidth |
| Theorem 5, earlier form (orders between 0 and n) | `Conversions.closed_system` | ContrastBound |
| Proposition 2, existence of r and signs of trace and determinant, only A exchanged | `onset_bound_optimal` | OrderWidth |
| The same, both species exchanged | `onset_bound_optimal_both` | OrderWidth |
| Optimality for the Schnakenberg and Gray-Scott networks (Sec. S10): coefficients, trace, determinant, and limit of F_c | `textbook_optimal` | Textbook |
| Strict response bound for a network that includes the edges of diffusion (not used in the paper any more) | `Net.response_bound_strict` | Endpoint |
| Theorem 1 with the path force and the strict sign (not used in the paper any more) | `minimum_drive_strict`, `onset_bound_strict` | Endpoint |
| Proposition 4 (i), Theorem 2 for M tanh(F/4) <= 1 at all compositions | `Conversions2.one_exchanged_le` | Endpoint |
| Proposition 4 (ii), Theorem 3 for F_c <= F_0(M) | `Conversions.both_exchanged_le` | BothExchanged |

## What is assumed about diffusion

Theorem 1 is finite-dimensional and assumes nothing about differential equations beyond its
starting point, the linearized equation at a zero growth rate.

Theorem 2 takes the maximum principle as a hypothesis: the divergence of the diffusion flux is not
positive where the activity is largest and not negative where it is smallest.

Theorems 3 to 5 use the structure `Diffusion`, which lists the properties of L = -(Laplacian):

1. L is linear and vanishes on constants.
2. L u >= 0 where u is largest (maximum principle, including the boundary).
3. The integral of phi(u) L u is not negative for nondecreasing continuous phi (integration by parts).

For the Laplacian on a periodic domain, a smooth bounded domain, or a box these are standard facts.
They are not derived in Lean. Diffusion between finitely many compartments satisfies them, which is
proved in `Diffusion.graph`. Theorem 5 also assumes that L u = 0 only for constant u (connected
domain).

## What is not formalized

- Theorem 1 at K = 0, and the statements on oscillatory instabilities around it.
- Theorem 4 (a): Step 1, which derives a_B(max a_A) <= a_B(min a_A) from a monotonic profile.
  Everything after Step 1 is proved.
- Proposition 2: that F_c = 2 ln r and that a, b are the derivatives of R (elementary), and the
  bifurcation in part (iii). Proposition 3. The sharper form of Theorem 2.
- Corollary (iii), (iv), the second (sinh) form of the contrast bound, front solutions, and all
  numerical results.

## Notes on the proofs and differences from the paper

- The response bound is proved directly, as in Sec. S9 of the Supplemental Material. The proof removes the edge e, observes
  that delta - j r is a stationary state of the remaining network, and uses its extremum principle.
- In Theorem 3, Case 1, the test functions are phi(x) = l(x) - y* and psi(y) = y - y*. The inverse
  of l is not needed.
- The correlation inequality is derived from (integral of w L w) >= 0, without eigenfunctions.
- The affinity hypotheses of Theorems 3 and 4 and of the earlier form of Theorem 5 are one-sided: only ln(q_e p_e' / (p_e q_e')) <= F for a
  catalyzed reaction e is needed, not its absolute value.
