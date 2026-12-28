# Code and data for "Minimum Thermodynamic Drive for Turing Patterns"

The scripts were extracted from the calculation record. Each block `# %% [n]` is one recorded cell, and the blocks of one script must be run in order in one Python session. The files in `logs` hold the printed output of the same cells. The programs were written and run with an AI tool (chatGPT 6.0 by openAI).

Requirements: Python 3, NumPy, SciPy, Matplotlib, mpmath, SymPy.

Setup: choose a work folder, set the environment variable `CS_WORKDIR` to it, copy `esh_branch.py`, `esh_newton.py`, `esh_window.py`, and `sjfig.py` into it, and copy the files of `data` and the scripts 08 and 09 into its subfolder `.cache`.

| Script | Content | Used for |
|---|---|---|
| 01 | Drive bound in published models | Letter, tightness |
| 02, 02b | Response bound, random search, and minimization with the path force F, which includes the edges of diffusion (weaker form of the bound) | Table S3, Sec. S8 |
| 03 | Earlier continuation from the longest mode only (source of the network parameters), search from large amplitude | Sec. S8 |
| 04, 04b | Both species exchanged: search, steps of the proof, front solution, search range | Secs. S6 to S8 |
| 05 | Figure 1 | Fig. 1 |
| 06 | Contrast bound, patterns with several extrema, fronts | Secs. S7 and S8, Table S2 |
| 07 | Closed systems, counterexample with negative orders | End Matter, Sec. S7 |
| 08, 09, 11 | Independent programs: front solution, minimization, model of Zhang et al. | Sec. S8 |
| 10 | Check of quoted numbers | Letter |
| 12 | Models that show the optimality of the bound, small-amplitude states, test of Eq. (S54), tests of the forms with spreads of orders | Secs. S6, S7, S10 |
| 13 | Recomputation of the discrete state that violates the contrast bound | Sec. S7 |
| 14 | Existence proof in exact rational arithmetic for the discrete state (60 compartments) | Sec. S7 |
| 15 | Pattern branches from the first linear instability, with the weakly nonlinear prediction of their initial direction and folds on two grids (uses `turing_branches.py`). `fold_candidates.csv` lists every turning point that was detected, with the end difference, the contrast, the mirror asymmetry, and the reason if it was not used | Figs. 2b and 2c, Sec. S8 |
| 16 | Figure 2, and Figs. 2 and 3 of the review manuscript | Fig. 2 |
| 17 | Recount of the samples in the tests of Theorem 3, Proposition 3, and Theorem 5 | Secs. S6, S8, S10 |
| 18 | Second calculation of all branches on a finer grid with shorter steps, compared with the result of script 15, one row per network in `check_of_branches.csv`. The lowest point counts as a fold if the fold is within 1e-8 of the lowest state in the drive. The column `fold_minus_lowest_state_in_dmu` lists the difference | Sec. S8 |
| 19 | Initial direction of all branches from a projection of the stationary equations on cosines, without the cubic coefficient, finite differences, and the continuation | Sec. S8 |
| 20 | Test of the two-point estimate in the proof of Proposition 3. The finite-difference grid can give ratios above 1, up to 1.14 on a coarse square. They decrease on finer grids and are errors of the grid. The estimate itself is proved for the continuous problem only | Sec. S10 |
| 21 | Tests of Theorem 1 with loops of reactions only: responses, random networks, networks with one driven reaction, and an example in which the path force is almost twice the fuel affinity | Letter, Secs. S4 and S8 |
| 22 | Minimization of the loop affinity. `minimum_loop_affinity.json` holds the result, the difference to the bound, the parameters of each minimum, and a check with 60 digits. Script 05 and Table S4 take their values from this file only | Fig. 1b, Table S4 |
| `lean` | Formal proofs in Lean 4, with their own README | Secs. S9 to S12 |

Scripts 14 to 16 and 18 to 20 run directly from the folder `scripts` and need no setup.

Data: `branch_parameters.json`, `branches_first_mode.csv`, `fold_candidates.csv` (all detected turning points, script 15), `check_of_branches.csv` (second calculation, script 18), `minimum_loop_affinity.json` (script 22), and `branch_states_first_mode.npy` (parameters, onsets, folds, and states of the branches in Fig. 2; the columns of the last file are exchange type, record, contrast, F_c, largest increase of a_A between neighbors divided by its range, condition of Proposition 3 or (b) satisfied, largest step of ln a_A, and ln a_B at the maximum minus ln a_B at the minimum of a_A). From the earlier calculation: `bruss_branches.pkl` (1995 branches, one species exchanged), `fold_search.pkl` (key `2x`: 922 branches, both species exchanged), `amp_pts.npy` (contrast, affinity, and branch index of 43,635 states), `amp_random.npy` (states from random starts), `tight*.pkl`, `tight*.json`, `minF_extra.json` (minimization, with the optimal parameters), `discrete_counterexample.json` (equations, parameters, and all activities with 40 digits).

Known limits of this package:
- Scripts 02b and 06 load functions from scripts 02 and 03 through `record.py`.
- The earlier calculation (scripts 03 and 04, `bruss_branches.pkl`, `fold_search.pkl`, `amp_pts.npy`) starts from the longest mode of the interval. In 238 of the 1995 networks a shorter mode is already unstable there on the 48-cell grid used then. In the continuous equations, and in script 15, the number is 237, because the first two modes of record 601 become unstable almost simultaneously. Its onsets and folds are superseded by script 15.
- `branches_first_mode.csv` lists for each branch the number of cells on the coarser and finer grid, the onset and the fold on both, the reduction (fold and onset on the finer grid), the cubic coefficient (positive: the branch starts toward a lower drive), the type of the lowest resolved point, and the reason why the continuation ended (`range`: the drive reached its limit; `near uniform state` and `near mirror-symmetric state`: the values at the two ends of the interval approached equality, and the path is expected to continue into its own mirror image; `steps`: limit of the number of steps). The last four columns give the affinity, the contrasts of a_A and a_B, and the largest difference between the logarithms of the activities and their mirror images in the last state. The lowest point refers to the followed segment.
- The adaptive steps of script 15 depend on rounding. The logs were made with Python 3.13.18, NumPy 2.5.3, SciPy 1.18.1, and Matplotlib 3.11.2 on Linux. On other platforms the number of recorded states can differ by a few percent, and a branch near the limits of the criteria can be classified differently. `SHA256SUMS.txt` lists the hashes of the data files, logs, and scripts.
- The fractions of networks with a fold reflect the sampling, which was concentrated at low drive. They are not natural frequencies.
- The random searches in scripts 02 and 06 had a time limit. The numbers of samples therefore depend on the computer.
- Pickle files should be opened only if their source is trusted.

## Reproduction on other computers

The numbers in the paper refer to the data files in this package. On another computer or with other versions of NumPy and SciPy, scripts 15, 18, 21, and 22 can give slightly different counts (stored states, detected turning points, random networks) and slightly different minima, because adaptive steps, singular vectors, and the minimizer depend on rounding. An independent run of script 15 gave 70,129 instead of 70,086 states and excluded 54 instead of 61 turning points with equal ends. The type of the lowest point agreed for all 2903 networks, and the folds agreed to within 6e-8.
