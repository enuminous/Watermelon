# Watermelon Lab

A reproducible lab for **A. Beth Jones’s Watermelon Equation and ORION / Tri-Sphere architecture (TGS:ATE)**. Why do the appendix’s exact 3, the oscillator’s baseline of 3, and a threshold near 3.08 appear together? The bench lets you change the inputs to each calculation and see what happens.

**[Download the interactive lab](https://github.com/enuminous/Watermelon/raw/refs/heads/main/index.html)** and open the HTML file in a browser. It runs offline. [Beth’s December 3 account](https://drive.google.com/file/d/1HeG9Nkeo2At-jwm6yXFkP1YnFzPpVDpa/view) · [Full bibliography and provenance](SOURCES.md) · [GitHub citation file](CITATION.cff)

The [Woo Council verdict](WOO-COUNCIL-VERDICT.md) traces what A. Beth Jones proposed, what Lean proved, and which physical claims the Grok, Gemini, and DeepSeek exchange added without measurements.

## Lean verification and release

The Lean package proves the round-trip criterion over the reals. For the reference settings, its certified interval is **3.08080668 < Jcrit < 3.08080669**. The rounded input 3.08 is below the boundary and 3.081 is above. The kernel also checks the grazing interval, the baseline turning radius, and the 13-of-27 result. The 135 displayed classifications are compared to the certified model in Actions. The sampled curves, periods printed by the browser, and finite-precision ODE integrations are computational replay outputs.

[Formal results, assumptions, and reproduction](FORMALIZATION.md) · [Verification runs](https://github.com/enuminous/Watermelon/actions/workflows/verify.yml) · [Versioned releases and evidence](https://github.com/enuminous/Watermelon/releases)

## Whose work this is

A. Beth Jones originated the Watermelon Equation, its spiritual interpretation, the Tri-Sphere architecture, and the baseline-drive interpretation. The initial article appeared on February 8, 2026. The 12J appendix and her December 3 account are cited separately so readers can follow her own development of the idea. The November numerical return-map work is credited to **Millie Sievert**. **Matthew Chenoweth Wright / Monolithic LLC** supplied the audit of the area assumption. This repository implements and checks the cited computational model. [Jones, original article](https://medium.com/@abethjones/the-watermelon-equation-a-leaked-protocol-for-escaping-the-simulation-52eece427313) · [Jones, V2.0](https://www.tgsate.com/cosmic-sandbox-master-summary/cst-master-documents/the-watermelon-equation-v2-0) · [Jones, December 3, §§2–3 and credits](https://drive.google.com/file/d/1HeG9Nkeo2At-jwm6yXFkP1YnFzPpVDpa/view)

## Three meanings of J

| Quantity | Definition | Finding |
|---|---|---|
| Appendix coefficient | Write the area in Planck areas as a = A/ℓₚ². The entropy relation is $S/k_B$ = a/4. Jones proposes $S/k_B$ = 12J. | J = a/48. Areas of 96, 144 and 192 yield 2, 3 and 4. A physical reason for selecting 144 remains open. |
| ORION baseline | The formal model defines drive as 3 + i with nonnegative intent i. Jones interprets the floor as the unseparated loop. | The floor is 3 by construction. In ORION-002, comparison with the chosen cutoff 3.08 is equivalent to comparing i with 0.08. |
| Oscillator threshold | J is the energy added at a completed central return. The critical J is the limiting loss on the repeating, wall-reflecting branch. | J must strictly exceed Jcrit ≈ 3.0808066847 at the reference settings. The required excess over baseline has infimum 0.0808066847. |

The model supplies no conversion from horizon area to oscillator kick. No physical frequency was measured. The digital-root observation in the early text has a simple arithmetic reading (144 ≡ 0 mod 9). Jones’s three renderings and her readings of protection, sensitivity, and intent belong to her interpretive framework. [Watermelon V2.0](https://www.tgsate.com/cosmic-sandbox-master-summary/cst-master-documents/the-watermelon-equation-v2-0) · [December 3 clarification](https://drive.google.com/file/d/1HeG9Nkeo2At-jwm6yXFkP1YnFzPpVDpa/view)

## Try the reference orbit

Leave damping at 0.08, angular frequency at 0.20, and the shelf width at 1. The shell radius is 12.

| Drive J | Result for a repeating orbit |
|---:|---|
| 3 | Interior cycle. Peak radius 10.89368196, below the shelf entrance at 11. |
| 3.07 or 3.08 | Between periodic branches. The inner cycle would extend onto the shelf and a repeating shell return is unavailable. |
| 3.081 | Repeating shell orbit. Period 83.45107 in model time. |
| 5 | Repeating shell orbit. Period 9.63861126, launch energy 7.26805081, local multiplier 0.46250917. |

Inner grazing occurs at J ≈ 3.05884339. At the upper limiting drive Jcrit the flat-shelf return takes infinite time. Reaching the wall once depends on launch energy and requires less shelf-entry speed than completing the round trip. The bench shows steady periodic branches. Initial-condition transients require a separate trajectory calculation.

Change the damping, angular frequency, or shelf width. Across the 27 discrete combinations in the upstream grid, the baseline of 3 supports a repeating shell orbit in **13**. The critical drives range from **1.02571731 to 6.05179334**. These counts describe the selected grid, with no probability assigned to its settings. [Sensitivity grid](results/sensitivity.csv) · [Reference outputs](results/reference.json)

## Reproduce

Python 3.9 or later, standard library only. From the repository root:

```sh
python3 lab.py
```

The command recomputes both thresholds in all 27 configurations, checks 135 periodic-branch cases against the committed browser data, and compares the reference orbit with published values. It exits nonzero on a discrepancy. Use `python3 lab.py --write` to regenerate the JSON, CSV, and the inline data in the offline HTML after an intentional model change.

The optional reference check compares all 54 thresholds to the pinned upstream implementation. In a disposable working directory, fetch and run [drv_exc_reference.py](https://github.com/enuminous/trisphere/blob/aa816ea3ccbf173dbc7c63c8b2dc556273e21a06/experiments/TRISPHERE-SD-001/drv_exc_reference.py) with NumPy and SciPy. The upstream program writes `results.json` beside itself. From this repository, use:

```sh
python3 lab.py --compare /path/to/upstream/results.json
```

The December 6, 2026 replay used Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0 for the upstream run. All 54 thresholds agreed within relative tolerance 10⁻¹². The upstream solver also integrated four ODE segments at J = 1.1 Jcrit for each setting. Its maximum period error was 6.9 × 10⁻¹⁰ and maximum loss error was 4.6 × 10⁻¹¹ against the piecewise analytic solutions. This is a within-project computational check.

## Model and method

In the interior, acceleration is −ω²ρ − γρ′. On the outer shelf the elastic restoring force vanishes, leaving −γρ′. The wall reverses velocity elastically. Each completed return to zero receives an energy increment J. Width b, inner radius a = 12 − b, and rates γ and ω parameterize this particular realization of Jones’s Equation 10. These dynamics and the ideal reflecting wall are explicit modeling choices.

* On the interior branch, β = √(ω² − γ²/4), period T = π/β, and launch energy E = J/[1 − exp(−γT)]. Solve for the drive at which the damped harmonic peak first equals a to find inner grazing.
* Let u be outward speed at a. From dv/dρ = −γ along the outbound flat shelf, arriving at the wall in finite time requires u > γb. A finite return across the shelf requires u > 2γb. The total shelf time is log[u/(u−2γb)]/γ.
* The program joins the harmonic outbound and inbound arcs to the shelf transit. The difference between launch and return kinetic energy gives the loss. Equating that loss to J gives the shell-branch fixed point. Evaluating its one-sided limit at u = 2γb gives Jcrit; equality has no finite round-trip period.
* On a regular shell branch, the published return-map derivative is exp(−γT) between successive launches. The browser samples one period and includes the peak or reflection point explicitly.

The displayed curves express the selected model in dimensionless coordinates. The relation of Beth’s geometric count to a physical horizon area, any universal drive floor, and any application to consciousness remain open. [Source register and earlier tests](SOURCES.md)
