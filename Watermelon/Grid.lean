import Watermelon.GridData
/-! All decisions below reduce using the Lean kernel. Each certificate refers to
the analytic formula, with exact rational inputs and outward enclosures. -/
noncomputable section
namespace Watermelon.Grid
open Interval
set_option maxHeartbeats 0
set_option maxRecDepth 100000

inductive Regime | interior | gap | shell
  deriving DecidableEq, Repr

def kicks : List ℚ := [3,3.07,3.08,3.081,5]

def classify (r : Row) (j : ℚ) : Option Regime :=
  if j < r.grazeExpr.box.lo then some .interior
  else if r.critExpr.box.hi < j then some .shell
  else if r.grazeExpr.box.hi < j ∧ j < r.critExpr.box.lo then some .gap
  else none

def agrees (r : Row) (ok : r.valid = true) (j : ℚ) : Regime → Prop :=
  let B := r.p.branch (r.physical_of_valid ok)
  fun regime => match regime with
    | .interior => (j:ℝ) < B.launch 0 - B.incoming B.step
    | .gap => B.launch 0 - B.incoming B.step < (j:ℝ) ∧ (j:ℝ) < B.critical
    | .shell => ∃! u : ℝ, B.step < u ∧ B.loss u = (j:ℝ)

theorem classification_sound (r : Row) (ok : r.valid = true) (j : ℚ) (s : Regime)
    (h : classify r j = some s) : agrees r ok j s := by
  obtain ⟨⟨gl,gh⟩,⟨cl,ch⟩⟩ := r.real_bounds ok
  unfold classify at h
  split at h
  next hlt =>
    cases h
    exact lt_of_lt_of_le (by exact_mod_cast hlt) gl
  next =>
    split at h
    next hgt =>
      cases h
      apply (Branch.regular_shell_iff _ _).2
      exact lt_of_le_of_lt ch (by exact_mod_cast hgt)
    next =>
      split at h
      next hc =>
        cases h
        exact ⟨lt_of_le_of_lt gh (by exact_mod_cast hc.1),
          lt_of_lt_of_le (by exact_mod_cast hc.2) cl⟩
      next => cases h

theorem all_certificates : rows.all Row.valid = true := by decide +kernel
theorem all_floor_decided : rows.all (fun r => decide (r.critExpr.box.hi < 3 ∨ 3 < r.critExpr.box.lo)) = true := by decide +kernel
theorem grid_dimensions : rows.length = 27 ∧ kicks.length = 5 ∧ (rows.map Row.p).Nodup := by decide +kernel
theorem all_regimes_decided : rows.all (fun r => kicks.all (fun j => (classify r j).isSome)) = true := by decide +kernel

def shellAtFloor (r : Row) : Prop :=
  ∃ hp : r.p.physical = true, ∃! u : ℝ, (r.p.branch hp).step < u ∧ (r.p.branch hp).loss u = 3

theorem floor_count : (rows.filter (fun r => @decide (shellAtFloor r) (Classical.propDecidable _))).length = 13 := by
  classical
  have eqs : rows.filter (fun r => @decide (shellAtFloor r) (Classical.propDecidable _)) = rows.filter Row.floorFlag := by
    apply List.filter_congr
    intro r hr
    have ok := List.all_eq_true.mp all_certificates r hr
    have apart := of_decide_eq_true (List.all_eq_true.mp all_floor_decided r hr)
    have equiv : shellAtFloor r ↔ r.floorFlag = true :=
      ⟨fun ⟨_,h⟩ => (r.floor_decision ok apart).mp h,
       fun h => ⟨r.physical_of_valid ok,(r.floor_decision ok apart).mpr h⟩⟩
    cases hh : r.floorFlag
    · exact decide_eq_false (by simpa [hh] using equiv)
    · exact decide_eq_true (equiv.mpr hh)
  rw [eqs]
  decide +kernel

theorem reference_critical :
    let B := row13.p.branch (by decide +kernel)
    (308080668/100000000 : ℝ) < B.critical ∧ B.critical < 308080669/100000000 := by
  have hx := (row13.real_bounds (by decide +kernel)).2
  have box : (308080668/100000000 : ℚ) < row13.critExpr.box.lo ∧ row13.critExpr.box.hi < 308080669/100000000 := by decide +kernel
  exact ⟨lt_of_lt_of_le (by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr box.1) hx.1,
    lt_of_le_of_lt hx.2 (by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr box.2)⟩

theorem reference_grazing :
    let B := row13.p.branch (by decide +kernel)
    (305884338/100000000 : ℝ) < B.launch 0 - B.incoming B.step ∧ B.launch 0 - B.incoming B.step < 305884339/100000000 := by
  have hx := (row13.real_bounds (by decide +kernel)).1
  have box : (305884338/100000000 : ℚ) < row13.grazeExpr.box.lo ∧ row13.grazeExpr.box.hi < 305884339/100000000 := by decide +kernel
  exact ⟨lt_of_lt_of_le (by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr box.1) hx.1,
    lt_of_le_of_lt hx.2 (by simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr box.2)⟩

theorem reference_boundary :
    let B := row13.p.branch (by decide +kernel)
    (¬ ∃! u : ℝ, B.step < u ∧ B.loss u = 3.08) ∧ (∃! u : ℝ, B.step < u ∧ B.loss u = 3.081) := by
  dsimp only
  rw [Branch.regular_shell_iff, Branch.regular_shell_iff]
  have h := reference_critical
  dsimp only at h
  constructor <;> linarith [h.1,h.2]

end Watermelon.Grid
