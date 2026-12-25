import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Multiset.Lattice
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.SetTheory.Cardinal.Finite

open scoped Classical

noncomputable def leeAntichains (D : YoungDiagram) : Finset (Finset (ℕ × ℕ)) :=
  D.cells.powerset.filter fun A => ∀ x ∈ A, ∀ y ∈ A, x ≤ y → x = y

noncomputable def leeNext (D : YoungDiagram) (A : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  let outside := D.cells.filter fun x => ¬ ∃ y ∈ A, x ≤ y
  outside.filter fun x => ∀ y ∈ outside, y ≤ x → y = x

noncomputable def leeOrbit (D : YoungDiagram) (A : Finset (ℕ × ℕ)) :=
  (leeAntichains D).filter fun B => ∃ k : ℕ, (leeNext D)^[k] A = B

noncomputable def leeBag (D : YoungDiagram) : Multiset (Multiset ℕ) :=
  ((leeAntichains D).image (leeOrbit D)).val.map fun O => O.val.map Finset.card

def leeSmall (D : YoungDiagram) : Prop :=
  0 < D.cells.card ∧ D.cells.card ≤ 100

def wishpool_target_prop : Prop :=
  Nat.card {s : Set YoungDiagram // ∃ D : YoungDiagram,
    leeSmall D ∧ s = {D, D.transpose}} = 821517786 ∧
  ∀ D E : YoungDiagram, leeSmall D → leeSmall E →
    leeBag D = leeBag E → D = E ∨ D = E.transpose
