import Watermelon.Shell
import Watermelon.Intervals

/-! The branch expression and its interval program share all model inputs.
Only rational enclosure proposals appear in the generated certificate rows. -/
noncomputable section
namespace Watermelon
open Real Interval
structure Inputs where
  gamma : ℚ
  omega : ℚ
  width : ℚ
  deriving DecidableEq, Repr

namespace Inputs
def radicand (p : Inputs) := p.omega^2-(p.gamma/2)^2
def beta (p : Inputs) : ℝ := √(p.radicand : ℝ)
def d (p : Inputs) : ℝ := p.beta * ((12-p.width : ℚ) : ℝ)
def k (p : Inputs) : ℝ := (p.gamma : ℝ)/p.beta
def step (p : Inputs) : ℝ := ((2*p.gamma*p.width : ℚ) : ℝ)
def physical (p : Inputs) : Bool := decide (0 < p.gamma ∧ 0 < p.omega ∧
  0 < p.width ∧ p.width < 12 ∧ 0 < p.radicand)
def branch (p : Inputs) (h : p.physical = true) : Branch where
  d := p.d
  k := p.k
  step := p.step
  d_pos := by
    simp only [physical,decide_eq_true_eq] at h
    exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast h.2.2.2.2))
      (by exact_mod_cast sub_pos.mpr h.2.2.2.1)
  k_pos := by
    simp only [physical,decide_eq_true_eq] at h
    exact div_pos (by exact_mod_cast h.1) (Real.sqrt_pos.2 (by exact_mod_cast h.2.2.2.2))
  step_pos := by
    simp only [physical,decide_eq_true_eq] at h
    unfold step; exact_mod_cast mul_pos (mul_pos (by norm_num : (0:ℚ)<2) h.1) h.2.2.1
end Inputs

/-- Three energy evaluations share the limiting return speed at the shelf entrance. -/
structure Row where
  p : Inputs
  rootBox : Box
  atanBase : Box
  atanOut : Box
  expBase : Box
  expOut : Box
  expReturn : Box
  deriving Repr

namespace Row
def formulas (r : Row) : Expr × Expr :=
  let beta := Expr.root r.p.radicand r.rootBox
  let d := beta.mul (.rat (12-r.p.width))
  let k := (Expr.rat r.p.gamma).div beta
  let half := Expr.rat 2
  let h := (k.mul d).div half
  let s := (Expr.rat (2*r.p.gamma*r.p.width)).add h
  let baseAngle := (h.div d).atan r.atanBase
  let outAngle := (s.div d).atan r.atanOut
  let halfPi := Expr.pi.div half
  let baseFactor := (k.mul (halfPi.sub baseAngle)).exp r.expBase
  let outFactor := (k.mul (halfPi.sub outAngle)).exp r.expOut
  let returnFactor := (k.mul (halfPi.add baseAngle)).exp r.expReturn
  let baseEnergy := ((d.mul d).add (h.mul h)).div half
  let outEnergy := ((d.mul d).add (s.mul s)).div half
  let returning := baseEnergy.div returnFactor
  ((baseEnergy.mul baseFactor).sub returning,(outEnergy.mul outFactor).sub returning)

def grazeExpr (r : Row) := r.formulas.1
def critExpr (r : Row) := r.formulas.2
def valid (r : Row) := r.p.physical && r.grazeExpr.valid && r.critExpr.valid
theorem physical_of_valid (r : Row) (ok : r.valid = true) : r.p.physical = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

def floorFlag (r : Row) := decide (r.critExpr.box.hi < 3)

theorem formula_matches (r : Row) (hp : r.p.physical = true) :
    let B := r.p.branch hp
    r.grazeExpr.val = B.launch 0 - B.incoming B.step ∧ r.critExpr.val = B.critical := by
  let B := r.p.branch hp
  let d := B.d
  let k := B.k
  let h := B.h
  let s := B.step + h
  let base := (d*d+h*h)/2
  let ret := base / exp (k*(π/2+arctan (h/d)))
  dsimp only [grazeExpr, critExpr, formulas, Expr.val, Prod.fst, Prod.snd]
  simp only [Rat.cast_ofNat]
  change base*exp (k*(π/2-arctan (h/d))) - ret = B.launch 0 - B.incoming B.step ∧
    ((d*d+s*s)/2)*exp (k*(π/2-arctan (s/d))) - ret = B.launch B.step - B.incoming B.step
  have incoming : B.incoming B.step = ret := by
    change edgeEnergy d (-k) (B.step-B.step-h) = _
    simp only [edgeEnergy, phase, sub_self, zero_sub, neg_div, arctan_neg, sub_neg_eq_add,
      neg_sq, neg_mul, Real.exp_neg, ret, base, pow_two, div_eq_mul_inv]
    ring
  rw [incoming]
  constructor
  · congr 1
    change _ = edgeEnergy d k (0+h)
    simp [edgeEnergy, phase, base, pow_two]
  · congr 1
    change _ = edgeEnergy d k s
    simp [edgeEnergy, phase, pow_two]

theorem real_bounds (r : Row) (ok : r.valid = true) :
    let B := r.p.branch (r.physical_of_valid ok)
    r.grazeExpr.box.Holds (B.launch 0 - B.incoming B.step) ∧ r.critExpr.box.Holds B.critical := by
  simp only [valid,Bool.and_eq_true] at ok
  obtain ⟨⟨hp,hg⟩,hc⟩ := ok
  exact ⟨(r.formula_matches hp).1 ▸ r.grazeExpr.sound hg,
    (r.formula_matches hp).2 ▸ r.critExpr.sound hc⟩

theorem floor_decision (r : Row) (ok : r.valid = true)
    (apart : r.critExpr.box.hi < 3 ∨ 3 < r.critExpr.box.lo) :
    (∃! u : ℝ, (r.p.branch (r.physical_of_valid ok)).step < u ∧
      (r.p.branch (r.physical_of_valid ok)).loss u = 3) ↔ r.floorFlag = true := by
  rw [Branch.regular_shell_iff]
  obtain ⟨hl,hh⟩ := (r.real_bounds ok).2
  simp only [floorFlag,decide_eq_true_eq]
  rcases apart with h | h
  · have h' : (r.critExpr.box.hi:ℝ)<3 := by exact_mod_cast h
    exact iff_of_true (hh.trans_lt h') h
  · have h' : (3:ℝ)<r.critExpr.box.lo := by exact_mod_cast h
    have hb : r.critExpr.box.lo ≤ r.critExpr.box.hi := by exact_mod_cast hl.trans hh
    exact iff_of_false (not_lt.mpr (h'.trans_le hl).le) (not_lt.mpr (h.trans_le hb).le)
end Row
end Watermelon
