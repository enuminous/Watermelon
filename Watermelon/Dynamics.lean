import Watermelon.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Positivity

noncomputable section
namespace Watermelon
open Real

/-- General damped harmonic segment, with initial position p and initial velocity
β*q - α*p. Here α = γ/2 and β² + α² = ω². -/
def harmonic (α β p q t : ℝ) := exp (-α*t) * (p*cos (β*t) + q*sin (β*t))
def velocity (α β p q t : ℝ) := harmonic α β (β*q-α*p) (-β*p-α*q) t

theorem harmonic_derivative (α β p q t : ℝ) :
    HasDerivAt (harmonic α β p q) (velocity α β p q t) t := by
  have ha := (Real.hasDerivAt_exp (-α*t)).comp t ((hasDerivAt_id t).const_mul (-α))
  have hb := (hasDerivAt_id t).const_mul β
  have hc := ((Real.hasDerivAt_cos (β*t)).comp t hb).const_mul p
  have hs := ((Real.hasDerivAt_sin (β*t)).comp t hb).const_mul q
  convert ha.mul (hc.add hs) using 1; simp [harmonic, velocity, Function.comp_def, id]; ring

theorem harmonic_ode (α β p q t : ℝ) :
    HasDerivAt (velocity α β p q) (-(β^2+α^2)*harmonic α β p q t -
      (2*α)*velocity α β p q t) t := by
  convert harmonic_derivative α β (β*q-α*p) (-β*p-α*q) t using 1
  simp only [velocity, harmonic]
  ring

theorem harmonic_energy_loss (α β p q t : ℝ) :
    HasDerivAt (fun s => (velocity α β p q s ^ 2 + (β^2+α^2)*harmonic α β p q s ^ 2)/2)
      (-(2*α)*velocity α β p q t^2) t := by
  convert (((harmonic_ode α β p q t).pow 2).add
    (((harmonic_derivative α β p q t).pow 2).const_mul (β^2+α^2))).div_const 2 using 1; ring

def shelfSpeed (γ u t : ℝ) := u * exp (-γ*t)
def shelfDisplacement (γ u t : ℝ) := (u - shelfSpeed γ u t)/γ

theorem shelf_ode (γ u t : ℝ) : HasDerivAt (shelfSpeed γ u) (-γ*shelfSpeed γ u t) t := by
  have h := ((Real.hasDerivAt_exp (-γ*t)).comp t ((hasDerivAt_id t).const_mul (-γ))).const_mul u
  convert h using 1; simp [shelfSpeed, Function.comp_def, id]; ring

theorem shelf_displacement_derivative (γ u t : ℝ) (hg : 0 < γ) :
    HasDerivAt (shelfDisplacement γ u) (shelfSpeed γ u t) t := by
  convert (((hasDerivAt_const t u).sub (shelf_ode γ u t)).div_const γ) using 1
  field_simp

theorem finite_crossing_iff (γ b u : ℝ) (hg : 0 < γ) (hb : 0 < b) (hu : 0 < u) :
    (∃ t : ℝ, 0 < t ∧ shelfDisplacement γ u t = b) ↔ γ*b < u := by
  constructor
  · rintro ⟨t, _, ht⟩
    have h := (div_eq_iff hg.ne').mp ht
    have hs : 0 < shelfSpeed γ u t := mul_pos hu (Real.exp_pos _)
    linarith
  · intro h
    have hr : 0 < (u-γ*b)/u := div_pos (by linarith) hu
    have hr1 : (u-γ*b)/u < 1 := (div_lt_one hu).mpr (by nlinarith [mul_pos hg hb])
    refine ⟨-log ((u-γ*b)/u)/γ, div_pos (neg_pos.mpr (log_neg hr hr1)) hg, ?_⟩
    unfold shelfDisplacement shelfSpeed
    rw [show -γ * (-log ((u-γ*b)/u)/γ) = log ((u-γ*b)/u) by field_simp]
    rw [exp_log hr]
    field_simp

theorem round_trip_speed_iff (γ b u : ℝ) (hg : 0 < γ) (hb : 0 < b) :
    (γ*b < u ∧ γ*b < u-γ*b) ↔ 2*γ*b < u := by
  constructor
  · rintro ⟨_, h⟩; linarith
  · intro h; constructor <;> nlinarith [mul_pos hg hb]

theorem inner_return (α β v : ℝ) (hb : 0 < β) :
    harmonic α β 0 (v/β) (π/β) = 0 ∧
    velocity α β 0 (v/β) (π/β) = -v * exp (-α * (π/β)) := by
  simp [harmonic, velocity, show β*(π/β) = π by field_simp]
  field_simp
  ring

/-- The inner excursion retains a fraction q of its launch energy before the next kick. -/
def nextEnergy (q J E : ℝ) := q*E + J

theorem inner_fixed_iff (q J E : ℝ) (hq : q < 1) :
    nextEnergy q J E = E ↔ E = J/(1-q) := by
  rw [eq_div_iff (by linarith : 1-q ≠ 0)]
  unfold nextEnergy
  constructor <;> intro h <;> linarith

theorem inner_error (q J E F : ℝ) : nextEnergy q J E - nextEnergy q J F = q*(E-F) := by
  unfold nextEnergy
  ring

end Watermelon
