# Lean formalization of the Watermelon Lab

The Watermelon Equation and Tri-Sphere architecture originate with **A. Beth Jones / TGS:ATE**. Her December 3 account distinguishes the three renderings, the baseline drive, and the physical interpretation of the appendix. The oscillator realization follows Millie Sievert’s numerical work. Matthew Chenoweth Wright supplied the audit of the physical-area assumption. See the [edition-by-edition bibliography](SOURCES.md) and [Beth’s clarification](https://drive.google.com/file/d/1HeG9Nkeo2At-jwm6yXFkP1YnFzPpVDpa/view).

## Claims checked by the kernel

| Claim | What the statement quantifies over | Lean source |
|---|---|---|
| The entropy factorization gives J = area/48, and gives 3 precisely at 144. The floor and rounded intent cutoff follow algebraically. | Real-valued normalized area and intent under the declared definitions. The digit-sum congruences are natural-number statements. | [Basic](Watermelon/Basic.lean) |
| The harmonic segment solves the damped radial equation, its energy decays at rate −γv², and its half-period gives the central return. | Signed damping parameter α = γ/2, positive damped angular frequency β for the return, and arbitrary initial-state coefficients. | [Dynamics](Watermelon/Dynamics.lean) |
| A finite one-way shelf flight needs u > γb. A finite round trip needs u > 2γb. The two transit times sum to log[u/(u−2γb)]/γ. | Positive damping and shelf width, an outward kick, ideal elastic reflection, and no distributed drive on the shelf. Equality cannot supply a finite return. | [Dynamics](Watermelon/Dynamics.lean) and [Flight](Watermelon/Flight.lean) |
| The harmonic interface is reached at the prescribed radius and speed. The polar energy formula equals the kinetic energy of that central launch. | Matched harmonic and force-free shelf segments. Time reversal provides the inward segment. | [Arc matching](Watermelon/Arc.lean) |
| On the regular shell branch, there is exactly one fixed point if and only if J > Jcrit. Its energy return multiplier is positive, less than 1, and equals exp(−γT). | Any positive normalized parameters d = βa, k = γ/β, and step = 2γb. The proof derives strict increase and unbounded growth of the loss from its derivative, then applies the intermediate value theorem. A fixed point here means one completed center-to-center excursion. | [Shell](Watermelon/Shell.lean) and [Arc](Watermelon/Arc.lean) |
| The interior energy fixed point reaches its maximum radius at its first turn. At the reference floor J = 3, the turning radius lies strictly between 10.89368 and 10.89369. | Positive kick and the specified underdamped realization, with radius 11 at the entrance to the outer shelf in the reference case. | [Interior branch](Watermelon/Interior.lean) and [Flight](Watermelon/Flight.lean) |
| The reference grazing drive lies in (3.05884338, 3.05884339). The reference shell-return critical drive lies in (3.08080668, 3.08080669). | Exact rational inputs γ = 2/25, ω = 1/5, b = 1, R = 12. Both enclosures apply to the real analytic formulas. | [Formula correspondence](Watermelon/Thresholds.lean) and [certified results](Watermelon/Grid.lean) |
| At the floor, precisely 13 of the 27 distinct parameter sets admit a unique shell orbit. Each of the 135 grid/kick combinations lies strictly in a decided branch. | The fixed Cartesian grid of three damping values, three frequencies, three widths, and five kicks. The count concerns a proposition about the real loss equation. | [Grid proofs](Watermelon/Grid.lean), [exact inputs and certificates](Watermelon/GridData.lean) |

The piecewise potential, central energy injection, and reflection rule are modeling assumptions. The real-valued area-to-entropy formula is an input from physics. No equation in this package identifies a horizon area with a kick. Claims about physical consciousness, spiritual meaning, and a universal frequency are outside the model. The threshold is specific to the chosen parameters.

## How the numbers become theorems

The Python generator proposes rational bounds for square roots, arctangents, and exponentials. Lean proves soundness of the interval operations over ℝ and checks every proposal through kernel reduction. Arctangent is bounded by two alternating polynomials whose error signs follow from their derivatives. Exponential bounds use the finite Taylor remainder from mathlib and argument reduction. The supplied proposals can be regenerated without network access. There is no floating-point input to the proofs. [Series bounds](Watermelon/Series.lean) · [Interval checker](Watermelon/Intervals.lean) · [Generator](scripts/certificates.py)

The release compares the exported Lean labels to the numerical implementation for each identical parameter tuple. The numerical job also executes the separate pinned upstream SciPy ODE reference. Periods and multipliers printed to many decimal places, plotted time samples, and browser rendering are checked by replay. Formal certification of each displayed floating-point digit would require separate numerical enclosures.

## Reproduce the official checks

Install the version in `lean-toolchain` through elan. From the repository root run:

```sh
python3 scripts/certificates.py --check
lake exe cache get
lake build
mkdir -p verification
lake env lean Audit.lean > verification/axioms.log
python3 scripts/audit_sources.py verification/axioms.log
lake env lean --run scripts/Export.lean > verification/certified-grid.csv
python3 scripts/check_labels.py verification/certified-grid.csv
python3 lab.py
```

Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` are pinned. The kernel audit enumerates theorem declarations in the project namespace and traverses their axiom dependencies. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. A separate inventory checks each named source theorem against the receipt. Lean generates additional internal declarations, which the receipt counts separately. [Axiom audit](Audit.lean) · [Dependencies](lake-manifest.json)

The GitHub release job requires successful kernel, numerical replay, and offline Chromium jobs on the same commit. The release assets include the standalone lab, source archive, JSON/CSV results, verification logs with the precise commit, and SHA-256 checksums. [Workflow](.github/workflows/verify.yml)
