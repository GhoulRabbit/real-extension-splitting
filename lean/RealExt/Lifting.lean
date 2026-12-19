import RealExt.Grid
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Abel

/-! Lifting criterion with an arbitrary quotient homomorphism.
Measurability and automatic continuity are handled in the paper. -/
namespace RealExt
variable {V X T : Type*} [AddCommGroup V] [AddCommGroup X] [AddCommGroup T]

theorem defect_difference (f g : V → X) (x y : V) :
    defect (fun z => f z - g z) x y = defect f x y - defect g x y := by
  unfold defect
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
  abel

theorem defect_zero_iff (f : V → X) (x y : V) :
    defect f x y = 0 ↔ f (x+y) = f x + f y := by
  rw [defect, sub_eq_zero, eq_comm]

theorem equal_defect_iff (f g : V → X) :
    (∀ x y, defect f x y = defect g x y) ↔
    (∀ x y, f (x+y) - g (x+y) = (f x - g x) + (f y - g y)) := by
  have h (x y : V) := defect_zero_iff (fun z => f z - g z) x y
  simp only [defect_difference, sub_eq_zero] at h
  exact forall_congr' (fun x => forall_congr' (h x))

theorem kernel_primitive_iff (q : X →+ T) (f : V → X) :
    (∃ g : V → X, (∀ x, g x ∈ q.ker) ∧ ∀ x y, defect f x y = defect g x y) ↔
    (∃ l : V →+ X, ∀ x, q (l x) = q (f x)) := by
  constructor
  · rintro ⟨g, hg, hd⟩
    have h := (equal_defect_iff f g).mp hd
    have h0 := h 0 0
    rw [add_zero] at h0
    have k0 : f 0 - g 0 = 0 := by
      apply add_left_cancel (a := f 0 - g 0)
      rw [← h0, add_zero]
    let l : V →+ X := { toFun := fun x => f x - g x, map_zero' := k0, map_add' := h }
    refine ⟨l, ?_⟩
    intro x
    change q (f x - g x) = q (f x)
    have hk : q (g x) = 0 := hg x
    rw [map_sub, hk, sub_zero]
  · rintro ⟨l, hl⟩
    refine ⟨fun z => f z - l z, ?_, ?_⟩
    · intro z
      change q (f z - l z) = 0
      rw [map_sub, hl, sub_self]
    · intro x y
      rw [defect_difference, (defect_zero_iff l x y).mpr (map_add l x y), sub_zero]

theorem same_slope (q : X →+ T) (f g : V → X) (h : ∀ x, q (f x) = q (g x)) :
    ∃ u : V → X, (∀ x, u x ∈ q.ker) ∧
      ∀ x y, defect f x y - defect g x y = defect u x y := by
  refine ⟨fun z => f z - g z, ?_, fun x y => (defect_difference f g x y).symm⟩
  intro x
  change q (f x - g x) = 0
  rw [map_sub, h, sub_self]

theorem kernel_defect (q : X →+ T) (f : V → X) (p : V →+ T)
    (h : ∀ x, q (f x) = p x) (x y : V) : defect f x y ∈ q.ker := by
  change q (f x + f y - f (x+y)) = 0
  rw [map_sub, map_add, h, h, h, map_add, sub_self]

end RealExt
