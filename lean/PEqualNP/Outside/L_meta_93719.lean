import PEqualNP.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace PEqualNP.Outside.L_meta_93719

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [6, 7]⟩,
    ⟨.or, [7, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [6, 10]⟩], 11⟩

def output (n : ℕ) : ℕ := if n = 2 then 8 else 11

end PEqualNP.Outside.L_meta_93719

theorem PEqualNP.Outside.L_meta_93719 : (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ → ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 6 ∧ ∀ n : ℕ, 2 ≤ n → n ≤ 3 → (∃ T : Set ℕ, o n ∈ T ∧ ∀ w ∈ T, (w < 6 → w < n ∨ (3 ≤ w ∧ w < 3 + n)) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ T)) ∧ ∀ u v : Fin 3, u.val < n → v.val < n → (C.wires (PEqualNP.Represents.oneEach u v)).getD (o n) false = xor (decide (u.val = 0)) (decide (v.val = 0))) := by
  refine ⟨PEqualNP.Outside.L_meta_93719.witness,
    PEqualNP.Outside.L_meta_93719.output, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2,
      PEqualNP.Outside.L_meta_93719.witness]
  · intro n hn hn'
    interval_cases n
    · constructor
      · refine ⟨{w | w ∈ ({0, 1, 3, 4, 6, 7, 8} : Finset ℕ)}, by decide, ?_⟩
        intro w hw
        simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          norm_num [PEqualNP.Outside.L_meta_93719.witness]
      · decide
    · constructor
      · refine ⟨{w | w ∈ Finset.range 12}, by decide, ?_⟩
        intro w hw
        change w ∈ Finset.range 12 at hw
        have hw' : w < 12 := Finset.mem_range.mp hw
        interval_cases w <;> norm_num [PEqualNP.Outside.L_meta_93719.witness]
      · decide
