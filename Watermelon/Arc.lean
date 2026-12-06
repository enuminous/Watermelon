import Watermelon.Shell

/-! Link the radial solutions to the polar energy map. A negative α describes
the time reversal of an incoming segment. -/
noncomputable section
namespace Watermelon
open Real

theorem phase_sin_pos (d s : ℝ) : 0 < sin (phase d s) := by
  simpa [phase, sin_pi_div_two_sub] using cos_arctan_pos (s/d)

theorem phase_cot (d s : ℝ) (hd : 0 < d) :
    d*cos (phase d s) = s*sin (phase d s) := by
  have h := tan_arctan (s/d)
  rw [tan_eq_sin_div_cos] at h
  have hc : cos (arctan (s/d)) ≠ 0 := (cos_arctan_pos _).ne'
  field_simp [hc, hd.ne'] at h
  simpa [phase,cos_pi_div_two_sub,sin_pi_div_two_sub,mul_comm] using h

def travel (β d s : ℝ) := phase d s / β
def centerSpeed (α β d s : ℝ) := d * exp (α * travel β d s) / sin (phase d s)

theorem matching_arc (α β a u : ℝ) (hb : 0 < β) (ha : 0 < a) :
    let d := β*a
    let s := u+α*a
    let t := travel β d s
    let v := centerSpeed α β d s
    harmonic α β 0 (v/β) t = a ∧ velocity α β 0 (v/β) t = u := by
  let d := β*a
  let s := u+α*a
  let t := travel β d s
  have hd : 0 < d := mul_pos hb ha
  have he : β*t = phase d s := by dsimp [t,travel]; field_simp
  have hs := (phase_sin_pos d s).ne'
  have hc := phase_cot d s hd
  change harmonic α β 0 (centerSpeed α β d s / β) t = a ∧ velocity α β 0 (centerSpeed α β d s / β) t = u
  have vEq : centerSpeed α β d s = d*exp (α*t)/sin (phase d s) := rfl
  simp only [velocity,harmonic,he,vEq,zero_mul,zero_add,mul_zero,sub_zero,neg_zero,zero_sub,
    neg_mul, Real.exp_neg]
  constructor
  · dsimp [d] at *
    field_simp [hs, hb.ne', Real.exp_ne_zero]
    ring
  · field_simp [hs,hb.ne',Real.exp_ne_zero]
    dsimp [d,s] at hc ⊢
    linear_combination (norm := ring_nf) exp (α * t) * β * hc

theorem arc_energy (α β d s : ℝ) (hd : 0 < d) :
    centerSpeed α β d s ^ 2 / 2 = edgeEnergy d (2*α/β) s := by
  have h := phase_cot d s hd
  have hs := phase_sin_pos d s
  have id : d^2 = (d^2+s^2)*sin (phase d s)^2 := by
    have hc : (d*cos (phase d s))^2 = (s*sin (phase d s))^2 := congrArg (fun x : ℝ => x^2) h
    linear_combination (norm := ring_nf) -(d^2) * Real.sin_sq_add_cos_sq (phase d s) + hc
  unfold centerSpeed edgeEnergy
  rw [div_pow,mul_pow,← Real.exp_nat_mul]
  push_cast
  rw [show (2:ℝ)*(α*travel β d s) = (2*α/β)*phase d s by unfold travel; ring]
  nth_rw 1 [id]
  field_simp [hs.ne']
  ring

theorem reverse_segment (α β p q finish t : ℝ) :
    HasDerivAt (fun s => -velocity (-α) β p q (finish-s))
      (-(β^2+α^2)*harmonic (-α) β p q (finish-t) -
       2*α*(-velocity (-α) β p q (finish-t))) t := by
  have h := ((harmonic_ode (-α) β p q (finish-t)).comp t
    ((hasDerivAt_const t finish).sub (hasDerivAt_id t))).neg
  convert h using 1
  dsimp
  ring

namespace Branch
variable (B : Branch)

/-- The upper threshold is always strictly above the grazing drive. -/
theorem grazing_lt_critical : B.launch 0 - B.incoming B.step < B.critical := by
  have hmono : StrictMonoOn B.launch (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact (continuous_iff_continuousAt.mpr fun x => (B.launch_derivative x).continuousAt).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      rw [(B.launch_derivative x).deriv]
      exact mul_pos hx (exp_pos _)
  have h := hmono (show (0:ℝ) ∈ Set.Ici 0 from le_refl (0:ℝ)) B.step_pos.le B.step_pos
  unfold critical loss
  linarith

/-- Dimensionless γT includes the harmonic arcs and the full shelf transit. -/
def dampedPeriod (u : ℝ) := B.k*(phase B.d (u+B.h) + phase B.d (u-B.step-B.h)) +
    log (u/(u-B.step))

theorem period_multiplier (u : ℝ) (hu : B.step < u) :
    deriv B.incoming u / deriv B.launch u = exp (-B.dampedPeriod u) := by
  have hp : 0 < u := lt_trans B.step_pos hu
  have hq := sub_pos.mpr hu
  rw [(B.incoming_derivative u).deriv,(B.launch_derivative u).deriv]
  unfold dampedPeriod launchFactor returnFactor
  rw [neg_add, Real.exp_add, Real.exp_neg (log _), Real.exp_log (div_pos hp hq),
      mul_add, neg_add, Real.exp_add, neg_mul, Real.exp_neg, Real.exp_neg]
  field_simp [hp.ne',hq.ne']
  ring

end Branch
end Watermelon
