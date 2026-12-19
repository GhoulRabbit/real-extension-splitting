import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

/-! Algebra of sections, the lattice correction and the doubling identity. -/
namespace RealExt
variable {V E D : Type*} [AddCommGroup V] [AddCommGroup E] [AddCommGroup D]

def defect (s : V → E) (x y : V) : E := s x + s y - s (x + y)

theorem defect_symmetric (s : V → E) (x y : V) :
    defect s x y = defect s y x := by
  unfold defect
  rw [add_comm x y, add_comm (s x) (s y)]

theorem defect_cocycle (s : V → E) (x y z : V) :
    defect s x y + defect s (x+y) z = defect s y z + defect s x (y+z) := by
  unfold defect
  rw [add_assoc x y z]
  abel

theorem section_grid (p : E →+ V) (s : V → E) (hs : ∀ v, p (s v) = v)
    (l : D →+ E) (n : V → D) (u : V → V) (x : V)
    (hu : u x = x - p (l (n x))) :
    p (s x - (l (n x) + s (u x))) = 0 := by
  rw [map_sub, map_add, hs, hs, hu]
  abel

theorem lattice_identity (s : V → E) (l : D →+ E) (n : V → D) (u : V → V) (x y : V) :
    defect s x y - defect (fun z => s z - (l (n z) + s (u z))) x y =
      s (u x) + s (u y) - s (u (x+y)) - l (n (x+y) - n x - n y) := by
  unfold defect
  rw [map_sub, map_sub]
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
  abel

theorem doubling (c : V → V → E)
    (hc : ∀ x y z, c x y + c (x+y) z = c y z + c x (y+z))
    (hs : ∀ x y, c x y = c y x) (x y : V) :
    c x x + c y y + c (x+x) (y+y) =
      c x y + c x y + c (x+y) (x+y) := by
  have a := hc x x (y+y)
  have b := hc x y y
  have d := hc x y (x+y)
  have e := hc y x y
  rw [hs y x, add_comm y x] at e
  rw [← add_assoc y x y, add_comm y x, add_assoc x y y] at d
  have h := add_left_cancel e
  rw [add_comm (c x x), add_assoc, a, ← add_assoc, ← b, h, add_assoc, ← d, ← add_assoc]

end RealExt
