# Chemical Limits on Spatial Resolution at Stationary Turing Onset

Supporting data, numerical tests, figure sources and Lean proofs for the Letter by Seok Joon Kwon. The quantities in the manuscript are tied to the archived inputs under data. The directory verification records an additional run. All paths below are relative to this archive.

## Fixed order and transport

| Result | Reproduction |
|---|---|
| S3, (B12) and (B13) | Script 34 selects 12 rational trial points in the proved window. The global lower bound uses convexity, rational derivatives, and a rational logarithm enclosure. The optimizer alone carries no certification. See data/frontier.csv. |
| S3, (B10a) | Script 36 computes lower and constructive upper bounds at 12 smaller wavenumbers in data/brackets.csv. These are brackets only. The reported ratio refers to the triangle witness. |
| S3, (B15) | Script 38 checks 72 first contacts, using exact rational fluxes, at 12 caps on either side of the passive-return transition below saturation. See data/caplimit.csv. |
| Counterexample search | Script 35 implements the three-channel reduction on each pair using rational arithmetic and reconstructs the projected contact for a biased double-channel ensemble. Script 29 also checks (B11) and the nontrivial cases of (B10). |
| Fig. 2 and Fig. S2 | Script 37 draws cost_letter.pdf and cost.pdf after scripts 34, 36 and 38. In Fig. 2(b) the horizontal coordinate uses twice the distance to the relevant ceiling. The asymptotic line for the saturated regime accounts for epsilon divided by that distance tending to sqrt(2). |

Script 39 checks how the interpretation changes if each literature ratio is treated as an illustrative cap. The column names in thresholds.csv refer to the turnover-time ratio required to reach either threshold. No measured cap or experimental threshold is assumed.

## Bulk results

The main and supplemental sources and the journal-facing files are in the separate submission archive. These calculations use the normalized ratio Y/X. Only at equal turnover times does it equal the ratio of the reported diffusion coefficients.

| Output | Location and meaning |
|---|---|
| Equation (10), S3 | Script 30 generates cap_sequence.csv (66 exact constructions approaching the ceiling) and weighted_sequence.csv (42 floating-point witnesses of three regimes). In the CSV files e denotes the reverse share. The signed order on A removal is the conversion order minus two. |
| Finite transport | Script 30 generates transport.csv from the four published central diffusion coefficients. Script 32 produces corners.csv from independent signed perturbations of the reported sizes. The table uses an illustrative wavelength of 100 micrometres. Coefficients are from [Müller et al., Science 336, 721 (2012)](https://doi.org/10.1126/science.1221920). No organism-specific kinetics, fit or experimental threshold is assumed. |
| Joint optimum at fixed cap (B11) | Script 33 evaluates 240 combinations in capped.csv and checks the closed form against direct scalar minimization on a grid and finite witnesses. |
| Supplemental Fig. S1 | Script 31 uses bulk.py and the central transport.csv. Script 26 draws the new dotted continuum bound in Fig. 1(c). |
| Signed-order check | Script 29 checks both new lower inequalities at the 773 tuned contacts. The column slack in triangles.csv retains the earlier linear comparison. See verification/R9 for the new minimum. |
| Lean | lean_bulk contains the new independent proof project with the original 40, the 24 fixed-order declarations and 36 R11 declarations and 32 R12 and 26 R13 checked declarations, its own pinned environment, checker, axiom output and proof map. The older lean directory retains its original toolchain. Neither project is built by the Python driver. |

## Reproduce the Letter

Use Python 3.12 and an isolated environment. The pinned versions are the ones used for the additional checks on Linux. The output directory must be empty. The commands below start in the unpacked archive.

~~~sh
python -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python reproduce.py ../quick-results
~~~

The quick check verifies the archive hashes, reconstructs the 16 optimized networks at 80 digits, runs scripts 23 and 28 for exact spectral and Hessian tests, repeats the 30,000 triangle tests in script 29 and the new bulk checks in scripts 30–39, repeats the discrete counterexample certificate, draws all five figures, scans all 2903 uniform branches without truncating the spatial modes, and reruns the 67 selected refinement cases. It does not open pickle files.

~~~sh
python reproduce.py ../full-results --full
~~~

This also reruns scripts 15, 19, 21 and 22. Use --refine-all to repeat the much longer second continuation for all records with script 18. Each numerical script has its own log. The command is intended for a multicore machine. An original run is retained in logs and additional tests in verification. Script 26 uses the archived inputs in both modes so that a rerun cannot silently change the published plots. Script 25 compares a fresh continuation against those inputs in full mode. If using the standalone scripts, supply a separate output directory whenever one is supported.

## Traceability

| Result | Inputs and computation |
|---|---|
| Fig. 1(a) | Schematic drawn by script 26 |
| Fig. 1(b), Table S4 | Script 22 optimizes the networks. Script 24 independently reads minimum_loop_affinity.json. The 16 points are feasible examples. The 32 positive neutral roots, spectral abscissas and margins appear in witness_checks.csv. |
| Fig. 1(c), Eqs. (A1) and (A2) | Script 23 checks the eight plotted examples in fixed_chi.csv. The excess in affinity is constant for these eight points. Script 26 plots three separate lower limits. |
| Continuum, Eq. (A3), and Sections S2–S3 | Script 28 checks the coefficient and derivative identities, 1792 interval examples at shrinking excess and 219 continuum optima. The exact parameters in spectrum.csv are rational. For the interval, r/r_limit = 1 + 2^(-m) with m in the last column. For the continuum the last column is unused. Unit activities, c_A=M+1 and c_B=1 apply to these examples. |
| Zero-mode controls | Script 28 verifies the unstable equality case, both singular alignments, the explicit composition derivative, the scalar band edge and the signs of the growth rates for the rounded matrices of S2. These checks supplement the analytic arguments. The separate lean_bulk project checks the normalized results listed above. |
| Signed-order triangles | Script 29 and data/triangles.csv give the independent two-species tests in S8. Each row records the zero-based index of a retained draw, the positive diagonal index (A=0), retuned mobilities, chi, the weighted order and the strict continuum slack. To recover any original draw use the recorded seed and the vectorized sampling order in the script. Numbers are double precision. |
| Eq. (7), Table S3, single fuel | Script 21 uses only reaction loops. It tests the largest detected positive root of each network. The log in verification includes the additional wavelength tests. |
| Fig. 3(a) | Script 26 solves the equations for record 1430 of the one-exchange ensemble. |
| Fig. 3(b) | Script 15 generates branches_first_mode.csv and fold_candidates.csv. Of 2901 branches, 2879 have first onset below 9 in the figure. |
| Fig. 3(c) | Script 26 selects the 23,858 monotone states in the plotting window, from branch_states_first_mode.npy. See Sec. S8 for the precise filters. |
| First instability and branch checks | Script 18 produced check_of_branches.csv. Script 19 solves the truncated cosine problem at 60 digits. Script 25 compares adaptive runs and refines a selected subset. Script 27 checks all nonnegative integer wavenumber indices at each sampled drive by minimizing a quadratic determinant. It cannot exclude crossings between sampled drives. |
| Discrete state | Script 14 verifies a stationary solution in 60 compartments with exact rational arithmetic. The example concerns a profile with several extrema outside the half-wave theorem. |
| Formal results | See lean/README.md and Sec. S12 for inputs, standard hypotheses and exclusions. The proof checker is independent of the Python driver. |

In script 21 the vector D in the neutral-mode computation is the diagonal of the mobility matrix, and the values in phi set the time response. In script 24, alpha0 and alpha1 are the maximum real parts of the growth rates at K equal to zero and one. The two slack columns use the larger positive neutral root. Merging identical equilibrium ratios, as specified in the paper, keeps the one-way turnover unchanged.

## Earlier comparison runs

The earlier additional run reproduced the 16 optimized parameter records byte for byte. The 2903 branch records matched in first mode and classification. The largest absolute change among 1805 refined fold affinities was 3.37e-7 or less. Adaptive sampling produced 70,129 states compared with 70,086 in the original files. The numbers of discarded equal-end turns were 54 and 61, with none below onset. The figures use the original sample. A 67-record subset of the fine solver was rerun in this additional check. The original 2903-row file remains the source of the full second-grid comparison. Last digits and adaptive sample counts can depend on the numerical libraries and platform.

## Earlier calculations

The original README is retained as Historical_notes.md to document the older exploratory scripts and file formats. Scripts 05 and 16 draw earlier versions of the figures. Scripts 26 and 37 draw the Letter figures. The old time-limited path-force survey was superseded by the reaction-loop survey in Table S3. Scripts 02, 02b, 03, 04 and their associated data remain for provenance. Script 22 also reads recorded Python cells from script 02. Run only trusted code, and open legacy pickle files only from a trusted archive. No pickle file is needed for the commands above.

The original computational work used Claude (Anthropic). The revision used ChatGPT (OpenAI, GPT-6) for analysis, additional code, Lean, verification and figure preparation. See the manuscript disclosure and Sec. S12.

## General cap and order, identifiability and independent checks (R11)

Use the Python environment in requirements.txt and a new output directory. The default driver also summarizes the archived movie measurements, reconstructs Fig. S3, and runs scripts 42 through 49 and 51 through 56. It makes no video download or SMT call.

| Script | Inputs and scope |
|---|---|
| 40_decide.py | Optional strict test of exp(Fc/2) < H for positive rational x, M, R and H in the ranges of S3. Install z3-solver==4.13.4.0 separately. An affirmative shortcut gives a feasible family. A negative shortcut uses necessary conditions. The remaining sparse system is the full decision problem in B18. A timeout is inconclusive. |
| 41_movie.py | Dúzs et al., Commun. Chem. 6, 3 (2023), https://doi.org/10.1038/s42004-022-00800-6, Supplementary Movies 1–3 (PMC9814632, CC BY 4.0). The derived table contains frame indices and two crop sizes per sampled frame. Raw videos are not enclosed. Constant crops have undefined normalized spectra. The descriptive middle-window peak is not interpreted as a wavelength of a suppressed pattern. |
| 42 | 96 constructions at 90-digit working precision for B19 and B20. The step column is the exponent of the small parameter. The measured excess in the table is the achieved order less the threshold. Only the analytical argument proves the limit. |
| 43 | 60 rational passive splits and signals.pdf. The experimental trace and the theoretical example are different systems. |
| 44 | general.csv encloses log costs by rational one-sided bounds with 9 decimal places. The construction need not be optimal. To query another point use python scripts/44_bounds.py . 1/2 5/2 10. |
| 45 | SymPy expansion and rational subdivision check the polynomial bounds used in the convexity argument of B12. This check is independent of the numerical optimizer. |
| 46 | Rational checks of the closed-cap reduction on 300 balanced graphs and 100 exact double-coincidence contacts. |
| 47 | B18a. Three rational parallel witnesses and an exact polynomial sign certificate on ten rectangles for every simple graph in the specified setting. The plotted simple witness in Fig. S2 is retained for comparison. |
| 48 | B18b, complete outer cover across arbitrary networks at M=2, x=1/10. Integer arithmetic in units of 1e-12. The script fails on an unresolved terminal box. |
| 49 | Exact polynomial subdivision on the surviving local domain, both for the lower cap and for excluding z <= 1/15 at the upper cap. |
| 50 | Optional repeat of the outer cover with a wider domain, altered partition, units 1e-15 and a feasible control. Shares inequalities with script 48. |

For example run the following from the replication root, with FFmpeg available for decoding and optional Z3 installed for the last line.

~~~sh
mkdir -p raw decoded
OPENBLAS_NUM_THREADS=1 python scripts/41_movie.py decoded raw --download
python scripts/40_decide.py 1/10 2 30 49/10 --ms 2500 --emit example.smt2
~~~

The download flag requests only missing files. To run offline supply m4.mp4, m5.mp4 and m6.mp4 under raw and omit the flag. Script 41 checks all three SHA-256 digests, frame dimensions, counts and both scale bars. Pixel rounding may depend on the FFmpeg version. Movie 1 supplies the reported measurements. Movies 2 and 3 are excluded from attribution to specific protocols. The videos are third-party experimental records. Results do not validate the affinity bound directly.

Script 40 uses H, not the affinity itself. Setting --ms 0 removes the final solver timeout. The restricted attempts can still time out. The SMT-LIB file is written only when the full branch is reached. verification/R11 contains example results in x M R H order and a historical SMT export. The original 2.5 and 30 second timeouts at H=5 are superseded by script 47. The R11 sweep is in final_thresholds.txt. At R11 the general solver timed out again at H=4.9. The subsequent B18b certificate excludes it independently. See scripts 47 to 49 together. Neither timeout is used as evidence of exclusion. A timeout can change with the platform. Algebraic decidability gives no runtime estimate. The Lean proof supplement has its own instructions under lean_bulk.

## How to check the interior optimum in isolation

Run scripts 47, 48 and 49 with Python and the listed SymPy version. No input data or SMT solver are required. Then compare the printed results with verification/R11/parallel.txt, global_projection.txt and bernstein.txt. Script 47 verifies exact feasible points and converts rational bounds to logarithms. The lower endpoint printed by 47 is a candidate until 48 and 49 succeed. The two scripts establish the outer cover and sign tests, respectively, using the analytical inequalities in S3. Variables in the code are local to each function. In script 48 lower and upper interval endpoints of z, b, V are l/r, b/B and v/V. The symbol L in reject is a lower bound on the second turnover. A local return of 2 requires the additional sign tests. Script 50 initializes its own scale and should run as a separate process. The current solver sweep and older stalled instances are included for traceability, not as part of the proof.

## Exact interior value and the transport threshold (R12)

The general question concerns the infimum of exp(Fc). B18c gives an exact algebraic root for M=2 and x=1/10 once the normalized transport cap is large enough. The saturation threshold for cost at this point is distinct from the ceiling threshold for accessible x. The impossibility result concerns arithmetic and radicals over rational inputs. It does not prohibit algebraic root isolation.

- Script 51 derives the quadratic discriminant, rational objective and two first-order polynomials, computes the resultant, reconstructs the balanced fluxes in the quotient ring, and isolates the cost and the transport threshold. It writes octic.csv. Columns Q and Z use ascending powers.
- Script 52 reads this table, independently checks degree patterns by finite-field gcd tests and verifies signs at rational endpoints. It does not import SymPy. The group-theoretic conclusion is in the supplement.
- Script 40 now uses these polynomials before the optional generic solver at M=2, x=0.1. The old timeout files in verification/R11 are historical. The example with H=4.9 is now rejected immediately and need not produce an SMT export.
- Script 53 produces gate_example.csv and gate_synthetic.csv using model data only. Run python scripts/53_gate.py --input data/gate_example.csv for the conditional readout. The included sample is synthetic. See MEASUREMENT.md for the file definition.
- Script 54 compares the explicit polynomials in the Lean sources against the rational formulas and the exact coefficient table. These four numbered additions are included in the default reproduction. The standalone project in lean_bulk adds 32 declarations. INDEPENDENT_REVIEW.md specifies a challenge for a future reviewer. No external review result is represented.

## Concentration at the interior optimum (R13)

The default replay now also calls independent/run.sh and compares its result byte for byte against verification/R13/independent.txt. Use GNU g++ with C++17, __int128 and UBSan installed alongside the pinned Python packages. The separate directory independent can be copied and run without any of the old scripts, outputs or data. It contains an implementation of the alternative S3 proof, a second sign calculation and positive and negative controls. See its README for endpoint conventions and exit behavior.

The bulk project retains all 132 prior declarations and adds 26 from ReturnCone, Rigidity, Transfer and InteriorShape. See lean_bulk/README.md for hypotheses. The original Python and Lean projects remain available for comparison. INDEPENDENT_REVIEW.md is for a future external check.

## R14. Sharp order concentration at a finite wavelength

Run `sh sharp/run.sh` separately from the historical `reproduce.py` workflow. Compare with `verification/R14/sharp.txt`. See sharp/README.md and S3, Eqs. (B18g)–(B18j), including the conditions for the last slab. The rational endpoint counterexample, four lower witnesses and two interval implementations can be checked separately in lean_bulk. The R13 verification log is retained. No observation in data/ measures the chemical driving threshold.

## Final Letter figure map

The new Fig. 2 is cost_letter.pdf, produced by script 37. The cutoff follows Eq. (10). The diamond is the isolated reciprocal root in S3 at the indicated fixed mode. The pair of return fractions is the normalized net current split of the affinity minimizer. Script 55 uses the interval reconstruction in sharp/slope.py and rational logarithm enclosures to verify the plotted numbers and entropy production identity. Script 26 generates prl_fig1.pdf and prl_fig3.pdf. Earlier logs and search scripts retain historical numbering. The original R14 proof files and stability checks are unchanged. Script 55 evaluates the affinity optimum. The entropy minimum at matched response is a separate result.

## R15. Net currents and entropy at matched response

Run python scripts/56_dual.py or use the default driver. Compare the output against verification/R15/dual.txt. Integer endpoints are in units of 1e-16. This script imports no earlier solver. It eliminates the two cycle constraints using successive discriminants, recovers repeated roots by polynomial gcd over the degree-eight number field, and compares both polynomials with data/octic.csv. It independently differentiates four forward and reverse laws, checks stationarity, turnover and the double root, and encloses logarithms with rational tests on the exponential series. Decimal arithmetic only proposes bounds. The code checks the constants of the analytic proof in S3. The earlier global lower bound for affinity is an input. Discriminants alone do not certify optimality. The entropy result fixes the entire reaction Jacobian in chemical potentials and both one-way turnovers at the specified optimum. Neither the entropy theorem nor the algebraic reconstruction in script 56 is claimed to have a complete Lean proof.

In the Lean 4.19.0 / Mathlib environment specified in lean_bulk, run from lean_bulk with "lake env lean ../verification/R15/Matched.lean". Compare the five axiom reports with verification/R15/axioms.txt. These additional declarations prove the scalar implication for the smaller current, the exchange exclusion, the displacement bound, rigidity given the tangent estimate, and a polynomial identity for the entropy derivative. They do not derive the analytic or graph hypotheses. The default Python workflow does not run Lean or sharp/run.sh.
