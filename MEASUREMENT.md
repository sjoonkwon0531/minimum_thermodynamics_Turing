# Conditional reversal test for the four-channel example

A source measurement on a clamped state is needed. The concentration movie in the archive cannot supply it. This protocol is a measurement design and has not been performed.

For a single channel the change of source along its signed stoichiometric column after a positive selective change of the common rate prefactor has sign equal to the sign of p/q minus y, where y is target activity divided by source activity. A zero of this response identifies the intrinsic ratio. A strictly positive lower limit on the response at low y and a strictly negative upper limit at high y bracket the ratio. Use common standardized activity units and fixed reservoirs. The sign method does not require linear kinetics.

## Applicability

Verify the reaction list, activities and the possibility of changing one channel at a time. Hold the reservoirs, the activities and other channels fixed during each comparison. Check perturbation selectivity by independent controls and compare multiple perturbation amplitudes. Include a sham perturbation. A response of unresolved sign, a possible missed pathway or the wrong topology makes the claimed interval inapplicable. Include activity calibration error by moving the low endpoint down and the high endpoint up after establishing the response signs. Use simultaneous confidence bounds across channels if claiming statistical coverage. The checker does not calculate confidence bounds.

## CSV readout

One row per independently resolved channel, with a unique nonempty id. All numbers are integers, decimals or fractions. Use role conversion for the active B to A edge, passive for the passive B to A edge, inlet for the reservoir to B edge, and outlet for each A to reservoir edge. The checker assumes one channel of each of the first three roles and at least one outlet. Only the conversion is active. Each outlet and the two conversions must have known distinct ratios within their respective pairs, or be correctly merged before interpreting the order. A numerical interval does not establish distinctness by itself.

| Column | Interpretation |
|---|---|
| id | Channel label |
| role | One of the above roles |
| low, high | Conservative lower and upper bounds on the activity ratio y at reversal |
| positive_lower | Strictly positive lower bound on the oriented response at the lower scan point |
| negative_upper | Strictly negative upper bound on the oriented response at the upper scan point |

Keep the synthetic files separate from observed data. The checker returns an interval for Fc. It cannot infer M or chi from this table. Calibrated rates near a uniform reference state and independent control of activities are needed to estimate the prefactor derivatives. If the homogeneous state is unstable, the reaction class fails, an unknown reservoir changes during the scan, or the observed wavelength is a later nonlinear pattern, the first-contact comparison is not interpretable.

## Testing the inequality

Use independent data to bound the total order, the turnover times, the mobility and the first stationary wavenumber. Record spectral uncertainty and finite-domain mode spacing. A robust contradiction requires the upper limit of observed Fc to lie strictly below the theoretical lower limit over the entire allowed input region. The single-point optimum at x=0.1 cannot be extended by rounding a measured x to one decimal place. Passing a necessary inequality does not prove optimality.

## Resolution required for the interior concentration bound

The guaranteed slab has logarithmic width Delta = 2 ln(4.941) - ln(E*) = 0.00026072211336... . A three-link product of independent ratio intervals [rho_i (1-u), rho_i (1+u)] has log width 3 ln[(1+u)/(1-u)] in a fixed orientation, including inversions. To make that entire width fit within Delta requires u <= tanh(Delta/6), approximately 0.00004345. This is a worst-case design calculation conditional on the brackets and the exact two-species, M=2, chi=0.1 assumptions. It does not guarantee correct placement of the interval or model identification. The one-percent synthetic example does not resolve this window. A wider affinity test such as exclusion below ln 29 for simple networks is a different experiment.
