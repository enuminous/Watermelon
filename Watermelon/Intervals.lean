import Watermelon.Series
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Proof-carrying intervals. The generator may suggest any endpoints. Every
transcendental enclosure must pass the rational side conditions in Lean. -/
namespace Watermelon.Interval
open Real Watermelon.Series

structure Box where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

def Box.Holds (b : Box) (x : ℝ) := (b.lo : ℝ) ≤ x ∧ x ≤ (b.hi : ℝ)
def exactQ (q : ℚ) : Box := ⟨q,q⟩
def piBox : Box := ⟨3.14159265358979323846, 3.14159265358979323847⟩
def smallLo (q : ℚ) := expPoly (q/4) - err
def smallHi (q : ℚ) := expPoly (q/4) + err

inductive Expr where
  | rat (q : ℚ) | pi | root (q : ℚ) (box : Box)
  | add (a b : Expr) | sub (a b : Expr) | mul (a b : Expr) | div (a b : Expr)
  | atan (a : Expr) (box : Box) | exp (a : Expr) (box : Box)
  deriving Repr

namespace Expr
noncomputable def val : Expr → ℝ
  | .rat q => q | .pi => Real.pi | .root q _ => √(q : ℝ)
  | .add a b => a.val+b.val | .sub a b => a.val-b.val
  | .mul a b => a.val*b.val | .div a b => a.val/b.val
  | .atan a _ => arctan a.val | .exp a _ => Real.exp a.val

def box : Expr → Box
  | .rat q => exactQ q | .pi => piBox | .root _ r | .atan _ r | .exp _ r => r
  | .add a b => ⟨a.box.lo+b.box.lo, a.box.hi+b.box.hi⟩
  | .sub a b => ⟨a.box.lo-b.box.hi, a.box.hi-b.box.lo⟩
  | .mul a b => ⟨a.box.lo*b.box.lo,a.box.hi*b.box.hi⟩
  | .div a b => ⟨a.box.lo/b.box.hi,a.box.hi/b.box.lo⟩

def valid : Expr → Bool
  | .rat _ | .pi => true
  | .root q r => decide (0 ≤ r.lo ∧ 0 ≤ r.hi ∧ r.lo^2 ≤ q ∧ q ≤ r.hi^2)
  | .add a b | .sub a b => a.valid && b.valid
  | .mul a b => a.valid && b.valid && decide (0 ≤ a.box.lo ∧ 0 ≤ b.box.lo)
  | .div a b => a.valid && b.valid && decide (0 ≤ a.box.lo ∧ 0 < b.box.lo)
  | .atan a r => a.valid && decide (0 ≤ a.box.lo ∧ r.lo ≤ lower a.box.lo ∧ upper a.box.hi ≤ r.hi)
  | .exp a r => a.valid && decide (|a.box.lo/4| ≤ 1 ∧ |a.box.hi/4| ≤ 1 ∧
      0 ≤ smallLo a.box.lo ∧ r.lo ≤ (smallLo a.box.lo)^4 ∧ (smallHi a.box.hi)^4 ≤ r.hi)

/-- Every accepted interval encloses the interpretation over the reals. -/
theorem sound (e : Expr) (ok : e.valid = true) : e.box.Holds e.val := by
  induction e with
  | rat q => exact ⟨le_rfl,le_rfl⟩
  | pi =>
    constructor
    · convert Real.pi_gt_d20.le using 1
    · convert Real.pi_lt_d20.le using 1
  | root q r =>
    simp only [valid, decide_eq_true_eq] at ok
    obtain ⟨hl,hh,ha,hb⟩ := ok
    have hq : (0:ℝ) ≤ (q:ℝ) := by exact_mod_cast (sq_nonneg r.lo).trans ha
    have ha' : (r.lo:ℝ)^2 ≤ q := by exact_mod_cast ha
    have hb' : (q:ℝ) ≤ (r.hi:ℝ)^2 := by exact_mod_cast hb
    have hh' : (0:ℝ) ≤ r.hi := by exact_mod_cast hh
    change (r.lo:ℝ) ≤ √(q:ℝ) ∧ √(q:ℝ) ≤ (r.hi:ℝ)
    constructor <;> nlinarith [Real.sqrt_nonneg (q:ℝ), Real.sq_sqrt hq]
  | add a b ia ib =>
    simp only [valid,Bool.and_eq_true] at ok
    obtain ⟨ha,ha'⟩ := ia ok.1; obtain ⟨hb,hb'⟩ := ib ok.2
    simpa [Box.Holds,box,val] using And.intro (add_le_add ha hb) (add_le_add ha' hb')
  | sub a b ia ib =>
    simp only [valid,Bool.and_eq_true] at ok
    obtain ⟨ha,ha'⟩ := ia ok.1; obtain ⟨hb,hb'⟩ := ib ok.2
    simpa [Box.Holds,box,val] using And.intro (sub_le_sub ha hb') (sub_le_sub ha' hb)
  | mul a b ia ib =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨oa,ob⟩,la,lb⟩ := ok
    obtain ⟨ha,ha'⟩ := ia oa; obtain ⟨hb,hb'⟩ := ib ob
    have la' : (0:ℝ) ≤ a.box.lo := by exact_mod_cast la
    have lb' : (0:ℝ) ≤ b.box.lo := by exact_mod_cast lb
    simpa [Box.Holds,box,val] using And.intro (mul_le_mul ha hb lb' (la'.trans ha))
      (mul_le_mul ha' hb' (lb'.trans hb) ((la'.trans ha).trans ha'))
  | div a b ia ib =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨oa,ob⟩,la,lb⟩ := ok
    obtain ⟨ha,ha'⟩ := ia oa; obtain ⟨hb,hb'⟩ := ib ob
    have la' : (0:ℝ) ≤ a.box.lo := by exact_mod_cast la
    have lb' : (0:ℝ) < b.box.lo := by exact_mod_cast lb
    simpa [Box.Holds,box,val] using And.intro
      (div_le_div₀ (la'.trans ha) ha (lb'.trans_le hb) hb')
      (div_le_div₀ ((la'.trans ha).trans ha') ha' lb' hb)
  | atan a r ia =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨oa,lp,low,high⟩ := ok
    obtain ⟨ha,hb⟩ := ia oa
    have lp' : (0:ℝ) ≤ a.box.lo := by exact_mod_cast lp
    have low' : (r.lo:ℝ) ≤ lower (a.box.lo:ℝ) := by
      unfold lower at low ⊢; exact_mod_cast low
    have high' : upper (a.box.hi:ℝ) ≤ r.hi := by
      unfold upper at high ⊢; exact_mod_cast high
    exact ⟨low' |>.trans (lower_bound _ lp') |>.trans (arctan_strictMono.monotone ha),
      (arctan_strictMono.monotone hb).trans ((upper_bound _ (lp'.trans (ha.trans hb))).trans high')⟩
  | exp a r ia =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨oa,al,ah,pos,lo,hi⟩ := ok
    obtain ⟨ha,hb⟩ := ia oa
    have al' : |(a.box.lo:ℝ)/4| ≤ 1 := by exact_mod_cast al
    have ah' : |(a.box.hi:ℝ)/4| ≤ 1 := by exact_mod_cast ah
    have castLo (q : ℚ) : ((smallLo q:ℚ):ℝ) = expPoly ((q:ℝ)/4) - err := by
      push_cast [smallLo, expPoly, err]; rfl
    have castHi (q : ℚ) : ((smallHi q:ℚ):ℝ) = expPoly ((q:ℝ)/4) + err := by
      push_cast [smallHi, expPoly, err]; rfl
    have ex4 (x : ℝ) : Real.exp x = (Real.exp (x/4))^4 := by
      convert Real.exp_nat_mul (x/4) 4 using 2; ring
    have p : (0:ℝ) ≤ (smallLo a.box.lo:ℝ) := by exact_mod_cast pos
    have l : (r.lo:ℝ) ≤ (smallLo a.box.lo:ℝ)^4 := by exact_mod_cast lo
    have h : (smallHi a.box.hi:ℝ)^4 ≤ r.hi := by exact_mod_cast hi
    rw [castLo] at p l
    rw [castHi] at h
    constructor
    · change (r.lo:ℝ) ≤ Real.exp a.val
      apply l.trans
      apply le_trans _ (Real.exp_le_exp.mpr ha)
      rw [ex4]
      exact pow_le_pow_left₀ p (exp_pair _ al').1 4
    · change Real.exp a.val ≤ (r.hi:ℝ)
      apply (Real.exp_le_exp.mpr hb).trans
      apply le_trans _ h
      rw [ex4]
      exact pow_le_pow_left₀ (exp_pos _).le (exp_pair _ ah').2 4
end Expr
end Watermelon.Interval
