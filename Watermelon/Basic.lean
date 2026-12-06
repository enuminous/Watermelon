import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic

/-! Algebraic claims of A. Beth Jones's Watermelon appendix and ORION baseline.
Area is measured in Planck areas and entropy in units of Boltzmann's constant. -/
noncomputable section
namespace Watermelon
def entropy (area : ℝ) : ℝ := area / 4
def appendixJ (area : ℝ) : ℝ := area / 48
def drive (intent : ℝ) : ℝ := 3 + intent

theorem appendix_iff (area j : ℝ) : entropy area = 12 * j ↔ j = appendixJ area := by
  unfold entropy appendixJ
  constructor <;> intro h <;> linarith

theorem appendix_three_iff (area : ℝ) : appendixJ area = 3 ↔ area = 144 := by
  unfold appendixJ
  constructor <;> intro h <;> linarith

theorem area_controls : appendixJ 96 = 2 ∧ appendixJ 144 = 3 ∧ appendixJ 192 = 4 := by
  norm_num [appendixJ]

theorem area_identifiable : Function.Injective appendixJ := by
  intro a b h
  unfold appendixJ at h
  linarith

theorem baseline : drive 0 = 3 := by norm_num [drive]
theorem augmented : drive 2 = 5 := by norm_num [drive]
theorem intent_cutoff (i c : ℝ) : c < drive i ↔ c - 3 < i := by unfold drive; constructor <;> intro h <;> linarith
theorem floor_iff (i : ℝ) : 3 ≤ drive i ↔ 0 ≤ i := by simp [drive]
theorem rounded_gate (i : ℝ) : (3.08 : ℝ) ≤ drive i ↔ 0.08 ≤ i := by
  unfold drive
  constructor <;> intro h <;> linarith
theorem digit_congruences : 144 % 9 = 0 ∧ 414 % 9 = 0 ∧ (144 : ℕ) ≠ 0 := by decide
end Watermelon
