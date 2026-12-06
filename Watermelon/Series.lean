import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Rational polynomial bounds used by the interval certificates.
The arctangent bounds follow by differentiating the two truncations. -/
namespace Watermelon.Series
open Real Finset

def upper {K : Type*} [Field K] (x : K) : K :=
  x - x^3/3 + x^5/5 - x^7/7 + x^9/9 - x^11/11 + x^13/13 - x^15/15 + x^17/17

theorem upper_bound (t : ℝ) (ht : 0 ≤ t) : arctan t ≤ upper t := by
  let f := fun x : ℝ => upper x - arctan x
  have hd (x : ℝ) : HasDerivAt f (x^18/(1+x^2)) x := by
    convert (((((((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 3)).add (((hasDerivAt_id x).pow 5).div_const 5)).sub (((hasDerivAt_id x).pow 7).div_const 7)).add (((hasDerivAt_id x).pow 9).div_const 9)).sub (((hasDerivAt_id x).pow 11).div_const 11)).add (((hasDerivAt_id x).pow 13).div_const 13)).sub (((hasDerivAt_id x).pow 15).div_const 15)).add (((hasDerivAt_id x).pow 17).div_const 17)).sub (hasDerivAt_arctan x) using 1
    dsimp
    field_simp
    ring
  have mono := monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    (fun x => by rw [(hd x).deriv]; positivity)
  have hh := mono ht
  dsimp [f] at hh
  simpa [upper, arctan_zero] using hh

def lower {K : Type*} [Field K] (x : K) : K :=
  x - x^3/3 + x^5/5 - x^7/7 + x^9/9 - x^11/11 + x^13/13 - x^15/15 + x^17/17 - x^19/19

theorem lower_bound (t : ℝ) (ht : 0 ≤ t) : lower t ≤ arctan t := by
  let f := fun x : ℝ => arctan x - lower x
  have hd (x : ℝ) : HasDerivAt f (x^20/(1+x^2)) x := by
    convert (hasDerivAt_arctan x).sub ((((((((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 3).div_const 3)).add (((hasDerivAt_id x).pow 5).div_const 5)).sub (((hasDerivAt_id x).pow 7).div_const 7)).add (((hasDerivAt_id x).pow 9).div_const 9)).sub (((hasDerivAt_id x).pow 11).div_const 11)).add (((hasDerivAt_id x).pow 13).div_const 13)).sub (((hasDerivAt_id x).pow 15).div_const 15)).add (((hasDerivAt_id x).pow 17).div_const 17)).sub (((hasDerivAt_id x).pow 19).div_const 19)) using 1
    dsimp
    field_simp
    ring
  have mono := monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    (fun x => by rw [(hd x).deriv]; positivity)
  have hh := mono ht
  dsimp [f] at hh
  simpa [lower, arctan_zero] using hh


def expPoly {K : Type*} [Field K] (x : K) : K :=
  ∑ m ∈ range 14, x^m / (m.factorial : K)

def err {K : Type*} [Field K] : K := 15 / ((14 : ℕ).factorial * (14 : K))

theorem exp_pair (x : ℝ) (hx : |x| ≤ 1) :
    expPoly x - err ≤ exp x ∧ exp x ≤ expPoly x + err := by
  have h := Real.exp_bound hx (n := 14) (by decide)
  have hp : |x|^14 ≤ (1 : ℝ)^14 := pow_le_pow_left₀ (abs_nonneg x) hx 14
  rw [one_pow] at hp
  have he : 0 ≤ err (K := ℝ) := by norm_num [err, Nat.factorial]
  have h' : |exp x - expPoly x| ≤ err := h.trans (by
    change |x|^14 * err ≤ err
    simpa using mul_le_mul_of_nonneg_right hp he)
  exact ⟨by linarith [(abs_le.mp h').1], by linarith [(abs_le.mp h').2]⟩

end Watermelon.Series
