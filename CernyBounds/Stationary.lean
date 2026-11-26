import CernyBounds.Counting
import CernyQE.Proofs.Rows2
import CernyQE.Proofs.Thm31

namespace CernyBounds

open CernyQE

variable {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]

/-- Possible masses of proper sets, from the starting mass up to (but excluding) full mass. -/
noncomputable def massLevels (α : Q → ℝ) (q₀ : Q) : Finset ℝ := by
  classical
  exact ((Finset.univ : Finset (Finset Q)).image (wt α)).filter
    (fun r => α q₀ ≤ r ∧ r < wt α Finset.univ)

omit [DecidableEq Q] in
/-- A chain of strictly increasing masses has at most one step for each eligible mass. -/
theorem stage_levels (α : Q → ℝ) (q₀ : Q) (K : ℕ → Finset Q) (J : ℕ)
    (start : K 0 = {q₀}) (finish : K J = Finset.univ)
    (rising : ∀ i j, i < j → j ≤ J → wt α (K i) < wt α (K j)) :
    (∀ i < J, wt α (K i) ∈ massLevels α q₀) ∧ J ≤ (massLevels α q₀).card := by
  classical
  have mass_start : wt α (K 0) = α q₀ := by simp [start, wt]
  have stage_mem (i : ℕ) (hi : i < J) : wt α (K i) ∈ massLevels α q₀ := by
    have lo : wt α (K 0) ≤ wt α (K i) := by
      by_cases h : i = 0
      · simp [h]
      · exact (rising 0 i (by omega) hi.le).le
    have topMass := rising i J hi le_rfl
    rw [finish] at topMass
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨K i, Finset.mem_univ _, rfl⟩,
      mass_start ▸ lo, topMass⟩
  have stages : J ≤ (massLevels α q₀).card := by
    rw [← Finset.card_range J]
    apply Finset.card_le_card_of_injOn (fun i => wt α (K i))
    · exact fun i hi => stage_mem i (Finset.mem_range.mp hi)
    · intro i hi j hj he
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      rcases lt_trichotomy i j with h | h | h
      · exact False.elim ((rising i j h hj'.le).ne he)
      · exact h
      · exact False.elim ((rising j i h hi'.le).ne he.symm)
  exact ⟨stage_mem, stages⟩

/-- Two independent restrictions on an extension chain: how many masses it can visit
and how many sets can have each of the highest costs. -/
theorem rt_le_levels (A : Automaton Q S) (sync : A.Synchronizing)
    (p : S → ℝ) (hp : IsLetterWeights p) (α : Q → ℝ) (positive : ∀ q, 0 < α q)
    (stationary : A.IsStationary p α) (q₀ : Q) (k : ℕ) (hk : k+1 ≤ Fintype.card Q) :
    A.rt ≤ (((massLevels α q₀).card * (Fintype.card Q-1-k) + tierSum k : ℕ) : ℕ∞) := by
  classical
  let n := Fintype.card Q
  have strongly := lem_2_1_proved A sync p hp α stationary positive
  obtain ⟨K,w,J,start,process⟩ := sec54_process_exists_proved A sync p hp α stationary positive
    {q₀} (Finset.singleton_nonempty _)
  have startNE : (K 0).Nonempty := by simp [start]
  obtain ⟨rising,distinct,nonempty,_,reset,_⟩ :=
    sec54_process_props_proved A α positive K w J process startNE
  have stages := (stage_levels α q₀ K J start process.2 rising).2
  let cost := fun i => (w i).length
  have paid (i : ℕ) (hi : i < J) : (cost i : ℕ∞) = A.cost α (K i) := (process.1 i hi).2.2.1
  have bounded (i : ℕ) (hi : i < J) : cost i ≤ n-1 := by
    have bound := (sec2_cost_bounds_proved A sync α positive (K i) (nonempty i hi.le)
      (process.1 i hi).1).1.2
    rw [← paid i hi] at bound
    exact_mod_cast bound
  have tiers (t : ℕ) (ht : t+2 ≤ n) :
      ((Finset.range J).filter (fun i => n-(t+2)+1 ≤ cost i)).card ≤ 2^(t+2)-2 := by
    apply le_trans _ (lem_2_4_proved A sync strongly α positive (t+2) (by omega) ht)
    apply Finset.card_le_card_of_injOn K
    · intro i hi
      obtain ⟨inRange,large⟩ := Finset.mem_filter.mp hi
      have before := Finset.mem_range.mp inRange
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, nonempty i before.le, (process.1 i before).1, ?_⟩
      rw [← paid i before]
      exact_mod_cast large
    · intro i hi j hj e
      exact distinct i j (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le
        (Finset.mem_range.mp (Finset.mem_filter.mp hj).1).le e
  have total := sum_cost_le n J cost bounded tiers k hk
  have final := total.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ stages) _)
  exact (reset ⟨q₀,start⟩).trans (Nat.cast_le.mpr final)

omit [DecidableEq Q] in
/-- Integral weights give a directly computable upper bound on the number of levels. -/
theorem card_massLevels_nat (u : Q → ℕ) (q₀ : Q) :
    (massLevels (fun q => (u q : ℝ)) q₀).card ≤ (∑ q, u q) - u q₀ := by
  classical
  let castNat := fun m : ℕ => (m : ℝ)
  let interval := Finset.Ico (u q₀) (∑ q, u q)
  have sub : massLevels (fun q => (u q : ℝ)) q₀ ⊆ interval.image castNat := by
    intro r hr
    obtain ⟨image,lo,hi⟩ := Finset.mem_filter.mp hr
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp image
    have sumCast (P : Finset Q) : wt (fun q => (u q : ℝ)) P = ((∑ q ∈ P, u q : ℕ) : ℝ) := by
      simp [wt]
    rw [sumCast] at lo
    rw [sumCast, sumCast] at hi
    refine Finset.mem_image.mpr ⟨∑ q ∈ T, u q, Finset.mem_Ico.mpr ⟨?_,?_⟩, (sumCast T).symm⟩
    · change (u q₀ : ℝ) ≤ ((∑ q ∈ T, u q : ℕ) : ℝ) at lo
      exact_mod_cast lo
    · exact_mod_cast hi
  calc
    _ ≤ (interval.image castNat).card := Finset.card_le_card sub
    _ ≤ interval.card := Finset.card_image_le
    _ = _ := by simp [interval]

theorem rt_le_integral (A : Automaton Q S) (sync : A.Synchronizing)
    (p : S → ℝ) (hp : IsLetterWeights p) (u : Q → ℕ) (positive : ∀ q, 0 < u q)
    (stationary : A.IsStationary p (fun q => (u q : ℝ))) (q₀ : Q) (k : ℕ)
    (hk : k+1 ≤ Fintype.card Q) :
    A.rt ≤ ((((∑ q, u q) - u q₀) * (Fintype.card Q-1-k) + tierSum k : ℕ) : ℕ∞) := by
  have posR (q : Q) : (0:ℝ) < u q := by exact_mod_cast positive q
  apply (rt_le_levels A sync p hp _ posR stationary q₀ k hk).trans
  exact Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_massLevels_nat u q₀)) _)

/-- A sufficient condition for the quadratic conjecture, with no restriction on alphabet size. -/
theorem reset_of_excess (A : Automaton Q S) (sync : A.Synchronizing)
    (p : S → ℝ) (hp : IsLetterWeights p) (u : Q → ℕ) (positive : ∀ q, 0 < u q)
    (stationary : A.IsStationary p (fun q => (u q : ℝ))) (q₀ : Q) (e : ℕ)
    (mass : (∑ q, u q) - u q₀ ≤ Fintype.card Q-1+e) (room : e+2 ≤ Fintype.card Q)
    (threshold : 2^(e+3) ≤ Fintype.card Q + e^2 + 3*e + 5) :
    ∃ w, A.IsReset w ∧ w.length ≤ (Fintype.card Q-1)^2 := by
  have plan := rt_le_integral A sync p hp u positive stationary q₀ (e+1) (by omega)
  apply minLen_le_iff.mp
  apply plan.trans
  apply Nat.cast_le.mpr
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ mass) _).trans
    (quadratic_arithmetic _ _ room threshold)

theorem reset_of_excess_two (A : Automaton Q S) (sync : A.Synchronizing)
    (p : S → ℝ) (hp : IsLetterWeights p) (u : Q → ℕ) (positive : ∀ q, 0 < u q)
    (stationary : A.IsStationary p (fun q => (u q : ℝ))) (q₀ : Q)
    (hn : 17 ≤ Fintype.card Q) (mass : (∑ q, u q) - u q₀ ≤ Fintype.card Q+1) :
    ∃ w, A.IsReset w ∧ w.length ≤ (Fintype.card Q-1)^2 := by
  apply reset_of_excess A sync p hp u positive stationary q₀ 2
  · omega
  · omega
  · norm_num
    omega

end CernyBounds
