import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Centered rounding with the half-open convention used in the paper. -/
namespace RealExt
noncomputable def nearest (x : ℝ) : ℤ := ⌊x + 1/2⌋
noncomputable def remainder (x : ℝ) : ℝ := x - nearest x
noncomputable def carry (x y : ℝ) : ℤ := nearest (x+y) - nearest x - nearest y

theorem remainder_bounds (x : ℝ) : -1/2 ≤ remainder x ∧ remainder x < 1/2 := by
  unfold remainder nearest
  have h := Int.floor_le (x + 1/2)
  have k := Int.lt_floor_add_one (x + 1/2)
  constructor <;> linarith

theorem carry_formula (x y : ℝ) :
    (carry x y : ℝ) = remainder x + remainder y - remainder (x+y) := by
  unfold carry remainder
  push_cast
  ring

theorem carry_bounds (x y : ℝ) : -1 ≤ carry x y ∧ carry x y ≤ 1 := by
  obtain ⟨hx,hx'⟩ := remainder_bounds x
  obtain ⟨hy,hy'⟩ := remainder_bounds y
  obtain ⟨hz,hz'⟩ := remainder_bounds (x+y)
  have h := carry_formula x y
  have low : (-2 : ℝ) < (carry x y : ℝ) := by linarith
  have high : (carry x y : ℝ) < 2 := by linarith
  have hl : (-2 : ℤ) < carry x y := by exact_mod_cast low
  have hh : carry x y < (2 : ℤ) := by exact_mod_cast high
  omega

theorem carry_cases (x y : ℝ) : carry x y = -1 ∨ carry x y = 0 ∨ carry x y = 1 := by
  have h := carry_bounds x y
  omega

theorem carry_cocycle (x y z : ℝ) : carry x y + carry (x+y) z = carry y z + carry x (y+z) := by
  unfold carry
  rw [add_assoc x y z]
  ring

theorem carry_symmetric (x y : ℝ) : carry x y = carry y x := by
  unfold carry
  rw [add_comm x y]
  ring

theorem scaled_formula (x y w : ℝ) :
    w * (carry (x/w) (y/w) : ℝ) =
      w * remainder (x/w) + w * remainder (y/w) - w * remainder ((x+y)/w) := by
  rw [carry_formula, add_div, mul_sub, mul_add]

end RealExt
