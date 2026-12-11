import Mathlib

def wishpool_target_prop : Prop :=
  ∀ r c : ℕ,
    ((4 ∣ r ∧ Odd c ∧ 3 ≤ c) ∨ (4 ∣ c ∧ Odd r ∧ 3 ≤ r)) →
    let validPacking : Finset (Finset (ℕ × ℕ)) → Prop := fun packing =>
      (∀ domino ∈ packing, ∃ p q : ℕ × ℕ,
        domino = {p, q} ∧ p.1 < r ∧ p.2 < c ∧ q.1 < r ∧ q.2 < c ∧
          Nat.dist p.1 q.1 + Nat.dist p.2 q.2 = 1) ∧
      (∀ first ∈ packing, ∀ second ∈ packing, first ≠ second →
        ∀ p ∈ first, ∀ q ∈ second, 2 ≤ Nat.dist p.1 q.1 + Nat.dist p.2 q.2)
    (∃ packing, validPacking packing ∧ packing.card = r * c / 4) ∧
      (∀ packing, validPacking packing → packing.card ≤ r * c / 4)
