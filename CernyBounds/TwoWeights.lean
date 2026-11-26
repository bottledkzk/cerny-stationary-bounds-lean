import CernyBounds.Stationary

namespace CernyBounds

open CernyQE

variable {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]

/-- Weight two on H and weight one on its complement. -/
def doubled (H : Finset Q) (q : Q) : ℕ := 1 + if q ∈ H then 1 else 0

theorem sum_doubled (H : Finset Q) : ∑ q, doubled H q = Fintype.card Q + H.card := by
  classical
  simp [doubled, Finset.sum_add_distrib]

theorem reset_of_three_doubled (A : Automaton Q S) (sync : A.Synchronizing)
    (p : S → ℝ) (hp : IsLetterWeights p) (H : Finset Q) (three : H.card = 3)
    (stationary : A.IsStationary p (fun q => (doubled H q : ℝ))) (hn : 17 ≤ Fintype.card Q) :
    ∃ w, A.IsReset w ∧ w.length ≤ (Fintype.card Q-1)^2 := by
  obtain ⟨q₀,hq₀⟩ := Finset.card_pos.mp (show 0 < H.card by omega)
  apply reset_of_excess_two A sync p hp (doubled H) (fun q => by simp [doubled]) stationary q₀ hn
  rw [sum_doubled, three]
  simp only [doubled, ite_eq_left hq₀]
  omega

end CernyBounds
