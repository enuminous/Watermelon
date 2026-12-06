import Watermelon.Dynamics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Watermelon
open Real Set

/-- Polar phase at a harmonic/shelf interface; positive even for negative s. -/
def phase (d s : ℝ) := π/2 - arctan (s/d)
def edgeEnergy (d k s : ℝ) := ((d^2+s^2)/2)*exp (k*phase d s)

theorem phase_pos (d s : ℝ) : 0 < phase d s := sub_pos.mpr (arctan_lt_pi_div_two _)

theorem phase_derivative (d s : ℝ) (hd : 0 < d) :
    HasDerivAt (phase d) (-d/(d^2+s^2)) s := by
  have h := (hasDerivAt_const s (π/2)).sub
    ((hasDerivAt_arctan (s/d)).comp s ((hasDerivAt_id s).div_const d))
  convert h using 1
  dsimp
  have hds : 0 < d^2+s^2 := by positivity
  field_simp
  ring

theorem edge_derivative (d k s : ℝ) (hd : 0 < d) :
    HasDerivAt (edgeEnergy d k) ((s - k*d/2)*exp (k*phase d s)) s := by
  have hp := (Real.hasDerivAt_exp _).comp s ((phase_derivative d s hd).const_mul k)
  have h := (((hasDerivAt_const s (d^2)).add ((hasDerivAt_id s).pow 2)).div_const 2).mul hp
  convert h using 1
  dsimp
  have hn : d^2+s^2 ≠ 0 := by positivity
  field_simp
  ring

/-- d = βa, k = γ/β and step = 2γb for inner radius a and shelf width b. -/
structure Branch where
  d : ℝ
  k : ℝ
  step : ℝ
  d_pos : 0 < d
  k_pos : 0 < k
  step_pos : 0 < step

namespace Branch
variable (B : Branch)
def h := B.k*B.d/2
def launch (u : ℝ) := edgeEnergy B.d B.k (u+B.h)
def incoming (u : ℝ) := edgeEnergy B.d (-B.k) (u-B.step-B.h)
def loss (u : ℝ) := B.launch u - B.incoming u
def critical := B.loss B.step
def launchFactor (u : ℝ) := exp (B.k*phase B.d (u+B.h))
def returnFactor (u : ℝ) := exp (-B.k*phase B.d (u-B.step-B.h))

theorem launch_derivative (u : ℝ) :
    HasDerivAt B.launch (u*B.launchFactor u) u := by
  have h := (edge_derivative B.d B.k (u+B.h) B.d_pos).comp u ((hasDerivAt_id u).add_const B.h)
  convert h using 1
  simp [Branch.h, launchFactor]
theorem incoming_derivative (u : ℝ) :
    HasDerivAt B.incoming ((u-B.step)*B.returnFactor u) u := by
  have h := (edge_derivative B.d (-B.k) (u-B.step-B.h) B.d_pos).comp u
    (((hasDerivAt_id u).sub_const B.step).sub_const B.h)
  convert h using 1
  simp [Branch.h, returnFactor]
  ring
theorem loss_derivative (u : ℝ) :
    HasDerivAt B.loss (u*B.launchFactor u-(u-B.step)*B.returnFactor u) u :=
  (B.launch_derivative u).sub (B.incoming_derivative u)

theorem loss_slope (u : ℝ) (hu : B.step ≤ u) : B.step < deriv B.loss u := by
  rw [(B.loss_derivative u).deriv]
  have h1 : 1 < B.launchFactor u := Real.one_lt_exp_iff.mpr (mul_pos B.k_pos (phase_pos _ _))
  have h2 : B.returnFactor u < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos B.k_pos) (phase_pos _ _))
  have ho := mul_lt_mul_of_pos_left h1 (lt_of_lt_of_le B.step_pos hu)
  have hi := mul_le_mul_of_nonneg_left h2.le (sub_nonneg.mpr hu)
  linarith

theorem loss_continuous : Continuous B.loss :=
  continuous_iff_continuousAt.mpr fun u => (B.loss_derivative u).continuousAt

theorem loss_increasing : StrictMonoOn B.loss (Ici B.step) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) B.loss_continuous.continuousOn
  intro u hu
  exact lt_trans B.step_pos (B.loss_slope u (interior_subset hu))

theorem loss_growth (u : ℝ) (hu : B.step ≤ u) :
    B.critical + B.step*(u-B.step) ≤ B.loss u := by
  let f := fun x => B.loss x - B.step*x
  have hd (x : ℝ) : HasDerivAt f (deriv B.loss x - B.step) x := by
    simpa [f, (B.loss_derivative x).deriv] using
      (B.loss_derivative x).sub ((hasDerivAt_id x).const_mul B.step)
  have mono : MonotoneOn f (Ici B.step) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x).deriv]
      exact sub_nonneg.mpr (B.loss_slope x (interior_subset hx)).le
  have h := mono (show B.step ∈ Ici B.step from (le_refl B.step)) hu hu
  dsimp [f] at h
  unfold critical
  linarith

/-- A positive-speed regular shell fixed point exists uniquely exactly above the threshold. -/
theorem regular_shell_iff (J : ℝ) :
    (∃! u : ℝ, B.step < u ∧ B.loss u = J) ↔ B.critical < J := by
  constructor
  · rintro ⟨u, ⟨hu, rfl⟩, _⟩
    exact B.loss_increasing (le_refl B.step) hu.le hu
  · intro hJ
    let top := B.step + (J-B.critical)/B.step
    have ht : B.step ≤ top := by dsimp [top]; linarith [div_pos (sub_pos.mpr hJ) B.step_pos]
    have grow := B.loss_growth top ht
    have he : B.step*(top-B.step) = J-B.critical := by dsimp [top]; field_simp [ne_of_gt B.step_pos]
    rw [he] at grow
    obtain ⟨u, hu, hval⟩ := intermediate_value_Icc ht B.loss_continuous.continuousOn
      (show J ∈ Icc (B.loss B.step) (B.loss top) from ⟨hJ.le, by linarith⟩)
    have strict : B.step < u := lt_of_le_of_ne hu.1 (by intro h; subst u; exact hJ.ne hval)
    refine ⟨u, ⟨strict,hval⟩, ?_⟩
    intro v hv
    exact B.loss_increasing.injOn hv.1.le strict.le (hv.2.trans hval.symm)

theorem fixed_point_balance (u J : ℝ) : B.incoming u + J = B.launch u ↔ B.loss u = J := by
  unfold loss
  constructor <;> intro h <;> linarith

theorem local_multiplier (u : ℝ) (hu : B.step < u) :
    0 < deriv B.incoming u / deriv B.launch u ∧ deriv B.incoming u / deriv B.launch u < 1 := by
  rw [(B.incoming_derivative u).deriv, (B.launch_derivative u).deriv]
  have hp : 0 < u*B.launchFactor u := mul_pos (lt_trans B.step_pos hu) (exp_pos _)
  have h := B.loss_slope u hu.le
  rw [(B.loss_derivative u).deriv] at h
  exact ⟨div_pos (mul_pos (sub_pos.mpr hu) (exp_pos _)) hp, (div_lt_one hp).mpr (by linarith [B.step_pos])⟩
end Branch
end Watermelon
