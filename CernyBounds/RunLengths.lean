import CernyBounds.Stationary

namespace CernyBounds.RunLengths

open CernyQE

/-- Record the last letter and the length of its current run, capped at eight.
The counter is stored starting at zero. -/
def automaton : Automaton (Bool × Fin 8) Bool where
  step q b := (b, if q.1 = b then ⟨min (q.2.val + 1) 7, by omega⟩ else 0)

theorem threshold_two : automaton.rt = 2 := by
  have reset : automaton.IsReset [false, true] := by exact ⟨(true, 0), by decide⟩
  have empty : ¬ automaton.IsReset [] := by unfold Automaton.IsReset; decide
  have single : ∀ b, ¬ automaton.IsReset [b] := by unfold Automaton.IsReset; decide
  apply le_antisymm (minLen_le_length reset)
  apply le_minLen_iff.mpr
  intro w hw
  match w with
  | [] => exact (empty hw).elim
  | [b] => exact (single b hw).elim
  | a :: b :: rest =>
    exact_mod_cast (show 2 ≤ (a :: b :: rest).length by simp only [List.length_cons]; omega)

private def level (i : ℕ) : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩

/-- For every choice of positive letter probabilities, removing any one state
still leaves integral stationary mass at least 32. The parity bound allows 30. -/
theorem remaining_mass (p : Bool → ℝ) (hp : IsLetterWeights p) (u : Bool × Fin 8 → ℕ)
    (positive : ∀ q, 0 < u q) (stationary : automaton.IsStationary p (fun q => (u q : ℝ)))
    (q₀ : Bool × Fin 8) : 32 ≤ (∑ q, u q) - u q₀ := by
  have preimages : ∀ (b : Bool) (i : Fin 6),
      automaton.pre {(b, level (i.val+1))} [true] =
        (if b = true then {(b, level i.val)} else ∅) ∧
      automaton.pre {(b, level (i.val+1))} [false] =
        (if b = false then {(b, level i.val)} else ∅) := by decide
  have total : p true + p false = 1 := by simpa [Fintype.sum_bool, add_comm] using hp.2
  obtain ⟨b, small⟩ : ∃ b, p b ≤ 1/2 := by
    by_cases h : p true ≤ 1/2
    · exact ⟨true, h⟩
    · exact ⟨false, by linarith⟩
  let z := fun i : Fin 8 => u (b, i)
  have double (i : Fin 6) : 2 * z (level (i.val+1)) ≤ z (level i.val) := by
    have balance := congrFun stationary.2 (b, level (i.val+1))
    rw [Automaton.vecMul_M, Fintype.sum_bool, (preimages b i).1, (preimages b i).2] at balance
    have eq : p b * (z (level i.val) : ℝ) = z (level (i.val+1)) := by
      cases b <;> simpa [z, wt] using balance
    have mult := mul_le_mul_of_nonneg_right small (show (0 : ℝ) ≤ z (level i.val) by positivity)
    have h : (2 : ℝ) * z (level (i.val+1)) ≤ z (level i.val) := by linarith
    exact_mod_cast h
  have weights : 32 ≤ z 0 ∧ 32 ≤ z 1 := by
    have h0 : 2*z 1 ≤ z 0 := double 0
    have h1 : 2*z 2 ≤ z 1 := double 1
    have h2 : 2*z 3 ≤ z 2 := double 2
    have h3 : 2*z 4 ≤ z 3 := double 3
    have h4 : 2*z 5 ≤ z 4 := double 4
    have h5 : 2*z 6 ≤ z 5 := double 5
    have pos : 0 < z 6 := positive _
    omega
  obtain ⟨r, different, heavy⟩ : ∃ r, r ≠ q₀ ∧ 32 ≤ u r := by
    by_cases eq : (b, (0 : Fin 8)) = q₀
    · exact ⟨(b, 1), by rw [← eq]; simp, weights.2⟩
    · exact ⟨(b, 0), eq, weights.1⟩
  have inside : r ∈ Finset.univ.erase q₀ := Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩
  have le := Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) inside
  have sum_all := Finset.sum_erase_add Finset.univ u (Finset.mem_univ q₀)
  omega

end CernyBounds.RunLengths
