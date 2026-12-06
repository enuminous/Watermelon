import Watermelon.Interior

noncomputable section
namespace Watermelon
open Real Set

/-- Time on a finite constant-drag leg from speed u to u-γb. -/
def transitTime (γ b u : ℝ) := log (u/(u-γ*b))/γ

theorem shelf_arrival (γ b u : ℝ) (hg : 0 < γ) (hb : 0 < b) (h : γ*b < u) :
    0 < transitTime γ b u ∧ shelfSpeed γ u (transitTime γ b u) = u-γ*b ∧
    shelfDisplacement γ u (transitTime γ b u) = b := by
  have hp := mul_pos hg hb
  have hu := lt_trans hp h
  have hw := sub_pos.mpr h
  have ratio : 1 < u/(u-γ*b) := (one_lt_div hw).2 (by linarith)
  have he : -γ*transitTime γ b u = -log (u/(u-γ*b)) := by
    unfold transitTime; field_simp; ring
  have hs : shelfSpeed γ u (transitTime γ b u) = u-γ*b := by
    unfold shelfSpeed
    rw [he,exp_neg,exp_log (div_pos hu hw)]
    field_simp
  refine ⟨div_pos (log_pos ratio) hg,hs,?_⟩
  unfold shelfDisplacement
  rw [hs]
  field_simp

theorem shelf_period (γ b u : ℝ) (hg : 0 < γ) (hb : 0 < b) (h : 2*γ*b < u) :
    transitTime γ b u + transitTime γ b (u-γ*b) = log (u/(u-2*γ*b))/γ := by
  have hp := mul_pos hg hb
  have hu : 0 < u := by linarith
  have hm : 0 < u-γ*b := by linarith
  have hw : 0 < u-γ*b-γ*b := by linarith
  unfold transitTime
  rw [←add_div,←log_mul (div_pos hu hm).ne' (div_pos hm hw).ne']
  rw [show u-γ*b-γ*b = u-2*γ*b by ring]
  rw [div_mul_div_cancel₀ hm.ne']

theorem velocity_by_phase (α β v t : ℝ) (hb : 0 < β) :
    velocity α β 0 (v/β) t * sin (phase β α) =
    exp (-α*t) * v * sin (phase β α - β*t) := by
  have hc := phase_cot β α hb
  simp only [velocity,harmonic,zero_mul,mul_zero,sub_zero,zero_sub,neg_zero,Real.sin_sub]
  field_simp
  linear_combination (norm := ring_nf) exp (-α*t)*v*sin (β*t)*hc

/-- The first velocity zero is a global maximum on the entire center-to-center
harmonic excursion, including the two endpoints. -/
theorem first_turn_max (α β v t : ℝ) (hb : 0 < β) (hv : 0 ≤ v)
    (ht : t ∈ Icc 0 (π/β)) :
    harmonic α β 0 (v/β) t ≤ harmonic α β 0 (v/β) (travel β β α) := by
  let turn := travel β β α
  let x := harmonic α β 0 (v/β)
  have ht0 : 0 ≤ turn := (div_pos (phase_pos _ _) hb).le
  have htπ : turn ≤ π/β := (div_le_div_iff_of_pos_right hb).2
    (by unfold phase; linarith [neg_pi_div_two_lt_arctan (α/β)])
  have he : β*turn = phase β α := by unfold turn travel; field_simp
  have der (z : ℝ) := harmonic_derivative α β 0 (v/β) z
  have cont : Continuous x := continuous_iff_continuousAt.mpr (fun z => (der z).continuousAt)
  have dif {S : Set ℝ} : DifferentiableOn ℝ x S :=
    fun z _ => (der z).differentiableAt.differentiableWithinAt
  have hs := phase_sin_pos β α
  by_cases early : t ≤ turn
  · have mono : MonotoneOn x (Icc 0 turn) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) cont.continuousOn dif
      intro z hz
      have hi : z ∈ Icc 0 turn := interior_subset hz
      have hlo : 0 ≤ phase β α - β*z := by linarith [mul_le_mul_of_nonneg_left hi.2 hb.le]
      have hhi : phase β α - β*z ≤ π := by
        have hphase : phase β α ≤ π := by unfold phase; linarith [neg_pi_div_two_lt_arctan (α/β)]
        linarith [mul_nonneg hb.le hi.1]
      rw [(der z).deriv]
      apply nonneg_of_mul_nonneg_left _ hs
      rw [velocity_by_phase α β v z hb]
      exact mul_nonneg (mul_nonneg (exp_pos _).le hv) (sin_nonneg_of_nonneg_of_le_pi hlo hhi)
    exact mono ⟨ht.1,early⟩ ⟨ht0,le_rfl⟩ early
  · have anti : AntitoneOn x (Icc turn (π/β)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) cont.continuousOn dif
      intro z hz
      have hi : z ∈ Icc turn (π/β) := interior_subset hz
      have hlo : 0 ≤ β*z - phase β α := by linarith [mul_le_mul_of_nonneg_left hi.1 hb.le]
      have hπ : β*z ≤ π := by linarith [(le_div_iff₀ hb).1 hi.2, mul_comm z β]
      have hhi : β*z - phase β α ≤ π := by linarith [phase_pos β α]
      have hn := sin_nonneg_of_nonneg_of_le_pi hlo hhi
      rw [(der z).deriv]
      apply nonpos_of_mul_nonpos_left _ hs
      rw [velocity_by_phase α β v z hb, ←neg_sub (β*z),sin_neg]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (exp_pos _).le hv) (neg_nonpos.mpr hn)
    exact anti ⟨le_rfl, htπ⟩ ⟨le_of_not_ge early,ht.2⟩ (le_of_not_ge early)

/-- The radius used by the lab is attained by a solution whose energy is a
fixed point of the harmonic return map. The maximum theorem above identifies
this turning point on the first excursion. -/
theorem inner_orbit_realizes_radius (B : Branch) (α β a J : ℝ)
    (hb : 0 < β) (ha : 0 < a) (hJ : 0 ≤ J) (hd : B.d = β*a) (hk : B.k = 2*α/β) :
    let v := sqrt (J/B.grazing) * centerSpeed α β (β*a) (α*a)
    let t := travel β β α
    harmonic α β 0 (v/β) t = B.turnRadius a J ∧
      nextEnergy B.retained J (v^2/2) = v^2/2 := by
  have hphase : travel β (β*a) (α*a) = travel β β α := by
    unfold travel phase
    rw [mul_div_mul_right _ _ ha.ne']
  have hmatch := (matching_arc α β a 0 hb ha).1
  simp only [zero_add,hphase] at hmatch
  have he := arc_energy α β (β*a) (α*a) (mul_pos hb ha)
  have hlaunch : B.launch 0 = edgeEnergy (β*a) (2*α/β) (α*a) := by
    unfold Branch.launch Branch.h
    rw [hd,hk,zero_add]
    congr 1
    field_simp
    ring
  rw [← hlaunch] at he
  dsimp only
  constructor
  · rw [Branch.harmonic_scale, hmatch]
    unfold Branch.turnRadius; ring
  · apply (inner_fixed_iff _ _ _ B.retained_between.2).2
    rw [mul_pow,sq_sqrt (div_nonneg hJ B.grazing_pos.le)]
    rw [show J/B.grazing*centerSpeed α β (β*a) (α*a)^2/2 =
      J/B.grazing*(centerSpeed α β (β*a) (α*a)^2/2) by ring,he,B.grazing_balance]
    field_simp [B.launch_at_graze_pos.ne', (sub_pos.mpr B.retained_between.2).ne']
    ring

end Watermelon
