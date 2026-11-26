import CernyBounds.Suffix
import CernyQE.Proofs.Basic

namespace CernyBounds.Example

open CernyQE

def automaton : Automaton (Fin 9) Bool where
  step q b := if b then ![8,2,1,3,0,4,3,5,0] q else ![2,6,7,1,5,4,1,0,0] q

def heavy : Finset (Fin 9) := {0,1,2}
noncomputable def fair (_ : Bool) : ℝ := 1/2

theorem fair_weights : IsLetterWeights fair := by
  constructor
  · intro b; norm_num [fair]
  · norm_num [fair, Fintype.sum_bool]

def witness : List Bool := "bbababbbabaaaababbaaabbaaabb".toList.map (· == 'b')

theorem witness_resets : automaton.IsReset witness ∧ witness.length = 28 := by
  refine ⟨⟨0, ?_⟩, ?_⟩ <;> decide

theorem stationary : automaton.IsStationary fair (fun q => (doubled heavy q : ℝ)) := by
  let u := doubled heavy
  have balance : ∀ q : Fin 9,
      (∑ i ∈ automaton.pre {q} [true], u i) + (∑ i ∈ automaton.pre {q} [false], u i) = 2*u q := by
    decide
  constructor
  · intro zero
    have h := congrFun zero 0
    norm_num [doubled, heavy] at h
  · funext q
    rw [Automaton.vecMul_M, Fintype.sum_bool]
    have mass (T : Finset (Fin 9)) : wt (fun q => (doubled heavy q : ℝ)) T =
        ((∑ i ∈ T, u i : ℕ) : ℝ) := by simp [wt,u]
    simp only [mass, fair]
    have h : ((∑ i ∈ automaton.pre {q} [true], u i : ℕ) : ℝ) +
        ((∑ i ∈ automaton.pre {q} [false], u i : ℕ) : ℝ) = 2*(u q : ℝ) := by
      exact_mod_cast balance q
    change _ = (u q : ℝ)
    linarith

/-- Apply the infinite-family result using the checked stationary vector. -/
theorem quadratic : ∃ w, automaton.IsReset w ∧ w.length ≤ 64 := by
  simpa using reset_of_three_doubled_nine automaton ⟨witness,witness_resets.1⟩ fair fair_weights
    heavy (by decide) stationary (by decide)

end CernyBounds.Example
