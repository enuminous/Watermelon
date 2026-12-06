import Watermelon.Arc
import Watermelon.Grid

noncomputable section
namespace Watermelon
open Real

theorem complementary_phases (d s : ℝ) : phase d s + phase d (-s) = π := by
  simp only [phase, neg_div, arctan_neg]
  ring

namespace Branch
variable (B : Branch)
def retained := exp (-(B.k*π))
def grazing := B.launch 0 - B.incoming B.step

theorem retained_between : 0 < B.retained ∧ B.retained < 1 :=
  ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos B.k_pos pi_pos))⟩

theorem grazing_balance : B.grazing = B.launch 0 * (1-B.retained) := by
  have hi : B.incoming B.step = B.launch 0 * B.retained := by
    unfold incoming launch edgeEnergy retained
    simp only [sub_self,zero_sub,neg_sq,zero_add,mul_assoc,← exp_add]
    congr 2
    linear_combination (norm := ring_nf) -B.k * complementary_phases B.d B.h
  unfold grazing
  rw [hi]
  ring

theorem launch_at_graze_pos : 0 < B.launch 0 := by
  unfold launch edgeEnergy
  have h := B.d_pos
  positivity

theorem grazing_pos : 0 < B.grazing := by
  rw [B.grazing_balance]
  exact mul_pos B.launch_at_graze_pos (sub_pos.mpr B.retained_between.2)

theorem inner_below_graze (J : ℝ) :
    J / (1-B.retained) < B.launch 0 ↔ J < B.grazing := by
  rw [B.grazing_balance,div_lt_iff₀ (sub_pos.mpr B.retained_between.2)]

/-- Linear harmonic displacement scales with launch speed. -/
theorem harmonic_scale (α β v scale t : ℝ) :
    harmonic α β 0 ((scale*v)/β) t = scale*harmonic α β 0 (v/β) t := by
  unfold harmonic; ring

/-- At fixed kick, the positive-speed turning radius is proportional to √(J/Jgraze). -/
def turnRadius (radius J : ℝ) := radius * sqrt (J/B.grazing)

theorem turn_radius_relation (a J : ℝ) (hJ : 0 ≤ J) :
    (B.turnRadius a J)^2 * B.grazing = a^2 * J := by
  unfold turnRadius
  rw [mul_pow, sq_sqrt (div_nonneg hJ B.grazing_pos.le)]
  field_simp [B.grazing_pos.ne']

theorem reference_turn_radius :
    let B := Grid.row13.p.branch (by decide +kernel)
    (10.89368 : ℝ) < B.turnRadius 11 3 ∧ B.turnRadius 11 3 < 10.89369 := by
  let C := Grid.row13.p.branch (by decide +kernel)
  change _ < C.turnRadius 11 3 ∧ C.turnRadius 11 3 < _
  have hg : (305884338/100000000 : ℝ) < C.grazing ∧ C.grazing < 305884339/100000000 :=
    Grid.reference_grazing
  have h := C.turn_radius_relation 11 3 (by norm_num)
  have hpos : 0 ≤ C.turnRadius 11 3 := by unfold turnRadius; positivity
  have low : (10.89368:ℝ)^2 * C.grazing < 11^2 * 3 := by nlinarith only [hg.2]
  have high : 11^2 * 3 < (10.89369:ℝ)^2 * C.grazing := by nlinarith only [hg.1]
  rw [← h] at low high
  have l := (mul_lt_mul_right C.grazing_pos).mp low
  have u := (mul_lt_mul_right C.grazing_pos).mp high
  constructor <;> nlinarith

end Branch
end Watermelon
