import CernyBounds.Suffix

namespace CernyBounds

open CernyQE

variable {Q S : Type*} [Fintype Q] [DecidableEq Q] [Fintype S]

/-- The capped cost of a visited mass can be budgeted separately for each integer.
The same global suffix count pays for all costs above the cap. -/
theorem rt_le_mass_budgets (A : Automaton Q S) (sync : A.Synchronizing)
    (p : S → ℝ) (hp : IsLetterWeights p) (u : Q → ℕ) (positive : ∀ q, 0 < u q)
    (stationary : A.IsStationary p (fun q => (u q : ℝ))) (q₀ : Q)
    (j : ℕ) (hj : 2 ≤ j) (hjn : j ≤ Fintype.card Q) (budget : ℕ → ℕ)
    (pays : ∀ T : Finset Q, u q₀ ≤ ∑ q ∈ T, u q → (∑ q ∈ T, u q) < ∑ q, u q →
      min (A.cost (fun q => (u q : ℝ)) T) ((Fintype.card Q - j : ℕ) : ℕ∞) ≤
        (budget (∑ q ∈ T, u q) : ℕ∞)) :
    A.rt ≤ (((∑ m ∈ Finset.Ico (u q₀) (∑ q, u q), budget m) + (2^j - 2) : ℕ) : ℕ∞) := by
  classical
  let α := fun q => (u q : ℝ)
  let h := Fintype.card Q - j
  have pos (q : Q) : 0 < α q := by
    change (0 : ℝ) < (u q : ℝ)
    exact_mod_cast positive q
  have real_mass (T : Finset Q) : wt α T = ((∑ q ∈ T, u q : ℕ) : ℝ) := by simp [wt, α]
  obtain ⟨K, w, J, start, proc⟩ := sec54_process_exists_proved A sync p hp α stationary
    pos {q₀} (Finset.singleton_nonempty _)
  obtain ⟨rising, _, _, _, reset, _⟩ := sec54_process_props_proved A α pos K w J proc
    (by simp [start])
  let mass := fun i => ∑ q ∈ K i, u q
  have inc (i l : ℕ) (hil : i < l) (hl : l ≤ J) : mass i < mass l := by
    have lt := rising i l hil hl
    simp only [real_mass, Nat.cast_lt] at lt
    exact lt
  have interval (i : ℕ) (hi : i < J) : mass i ∈ Finset.Ico (u q₀) (∑ q, u q) := by
    have first : mass 0 = u q₀ := by simp [mass, start]
    have last : mass J = ∑ q, u q := by simp [mass, proc.2]
    apply Finset.mem_Ico.mpr
    constructor
    · by_cases e : i = 0
      · exact e ▸ first.ge
      · exact first ▸ (inc 0 i (by omega) hi.le).le
    · exact last ▸ inc i J hi le_rfl
  have inj : Set.InjOn mass (Finset.range J : Set ℕ) := by
    intro i hi l hl eq
    rcases lt_trichotomy i l with lt | rfl | gt
    · exact False.elim ((inc i l lt (Finset.mem_range.mp hl).le).ne eq)
    · rfl
    · exact False.elim ((inc l i gt (Finset.mem_range.mp hi).le).ne eq.symm)
  have subset : (Finset.range J).image mass ⊆ Finset.Ico (u q₀) (∑ q, u q) := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    exact interval i (Finset.mem_range.mp hi)
  have capped (i : ℕ) (hi : i < J) : min (w i).length h ≤ budget (mass i) := by
    obtain ⟨lo, top⟩ := Finset.mem_Ico.mp (interval i hi)
    have hpays := pays (K i) lo top
    rw [← (proc.1 i hi).2.2.1] at hpays
    simpa only [h, mass, min_le_iff, Nat.cast_le] using hpays
  have extras := process_suffix_excess A sync p hp α pos stationary q₀ j hj hjn K w J start proc
  apply (reset ⟨q₀, start⟩).trans
  apply Nat.cast_le.mpr
  calc
    _ ≤ ∑ i ∈ Finset.range J, (budget (mass i) + ((w i).length - h)) := by
      apply Finset.sum_le_sum
      intro i hi
      have paid := capped i (Finset.mem_range.mp hi)
      omega
    _ = (∑ m ∈ (Finset.range J).image mass, budget m) +
        ∑ i ∈ Finset.range J, ((w i).length - h) := by
      rw [Finset.sum_add_distrib, Finset.sum_image inj]
    _ ≤ _ := Nat.add_le_add (Finset.sum_le_sum_of_subset_of_nonneg subset (by intros; omega)) extras

private theorem paired_budget (lo count B h d : ℕ) (small : count - lo ≤ 2 * B) :
    (∑ m ∈ Finset.Ico lo count, (if m % 2 = 0 then h else d)) ≤ B * (h + d) := by
  let f := fun m : ℕ => if m % 2 = 0 then h else d
  have whole : ∀ k : ℕ, (∑ m ∈ Finset.Ico lo (lo + 2 * k), f m) = k * (h + d) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show lo + 2 * (k + 1) = (lo + 2 * k + 1) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega), ih, Nat.succ_mul k (h+d)]
      dsimp [f]
      split <;> split <;> omega
  apply le_trans _ (whole B).le
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    obtain ⟨a, b⟩ := Finset.mem_Ico.mp hm
    exact Finset.mem_Ico.mpr ⟨a, by omega⟩
  · intros; omega

/-- It suffices that every odd mass can be changed to an even one within d
letters. The word is allowed to depend on the subset. -/
theorem rt_le_parity (A : Automaton Q S) (sync : A.Synchronizing)
    (p : S → ℝ) (hp : IsLetterWeights p) (u : Q → ℕ) (positive : ∀ q, 0 < u q)
    (stationary : A.IsStationary p (fun q => (u q : ℝ))) (q₀ : Q) (B d j : ℕ)
    (mass : (∑ q, u q) - u q₀ ≤ 2 * B) (hj : 2 ≤ j) (hjn : j ≤ Fintype.card Q)
    (change : ∀ T : Finset Q, (∑ q ∈ T, u q) % 2 ≠ 0 →
      ∃ v : List S, v.length ≤ d ∧ (∑ q ∈ A.pre T v, u q) % 2 = 0) :
    A.rt ≤ ((B * (Fintype.card Q - j + d) + (2^j - 2) : ℕ) : ℕ∞) := by
  let h := Fintype.card Q - j
  let budget := fun m : ℕ => if m % 2 = 0 then h else d
  have pays (T : Finset Q) : min (A.cost (fun q => (u q : ℝ)) T) (h : ℕ∞) ≤
      (budget (∑ q ∈ T, u q) : ℕ∞) := by
    by_cases e : (∑ q ∈ T, u q) % 2 = 0
    · simp [budget, e]
    · obtain ⟨v, length_v, even_v⟩ := change T e
      have different : (∑ q ∈ A.pre T v, u q) ≠ ∑ q ∈ T, u q := fun eq => e (eq ▸ even_v)
      have witness : wt (fun q => (u q : ℝ)) (A.pre T v) ≠ wt (fun q => (u q : ℝ)) T := by
        simpa [wt, ← Nat.cast_sum] using different
      have c : A.cost (fun q => (u q : ℝ)) T ≤ (v.length : ℕ∞) := minLen_le_length witness
      simpa [budget, e] using (min_le_left (A.cost (fun q => (u q : ℝ)) T) (h : ℕ∞)).trans
        (c.trans (Nat.cast_le.mpr length_v))
  apply (rt_le_mass_budgets A sync p hp u positive stationary q₀ j hj hjn budget
    (fun T _ _ => pays T)).trans
  exact Nat.cast_le.mpr (Nat.add_le_add_right (paired_budget _ _ B h d mass) _)

omit [Fintype Q] in
/-- A subset on the same side of both odd coordinates has even mass. -/
theorem even_mass_of_pair (u : Q → ℕ) {x y : Q} (different : x ≠ y)
    (odd_states : ∀ q, u q % 2 ≠ 0 ↔ q = x ∨ q = y)
    (K : Finset Q) (together : x ∈ K ↔ y ∈ K) : (∑ q ∈ K, u q) % 2 = 0 := by
  classical
  have rest (q : Q) (hx : q ≠ x) (hy : q ≠ y) : Even (u q) := by
    apply Nat.even_iff.mpr
    by_contra bad
    exact (odd_states q).mp bad |>.elim hx hy
  have even_sum (U : Finset Q) (hx : x ∉ U) (hy : y ∉ U) : Even (∑ q ∈ U, u q) := by
    exact Finset.even_sum _ fun q hq => rest q (fun eq => hx (eq ▸ hq)) (fun eq => hy (eq ▸ hq))
  by_cases hx : x ∈ K
  · have hy : y ∈ K.erase x := Finset.mem_erase.mpr ⟨different.symm, together.mp hx⟩
    have r := Nat.even_iff.mp (even_sum ((K.erase x).erase y) (by simp [different]) (by simp))
    have ox := (odd_states x).mpr (Or.inl rfl)
    have oy := (odd_states y).mpr (Or.inr rfl)
    have sx := Finset.sum_erase_add _ u hx
    have sy := Finset.sum_erase_add _ u hy
    omega
  · exact Nat.even_iff.mp (even_sum K hx (fun hy => hx (together.mpr hy)))

omit [Fintype S] in
/-- A word merging the only two odd states makes every inverse-image mass even. -/
theorem even_pre_of_merge (A : Automaton Q S) (u : Q → ℕ) {x y : Q} (different : x ≠ y)
    (odd_states : ∀ q, u q % 2 ≠ 0 ↔ q = x ∨ q = y)
    (v : List S) (merges : A.act x v = A.act y v) (T : Finset Q) :
    (∑ q ∈ A.pre T v, u q) % 2 = 0 :=
  even_mass_of_pair u different odd_states _ (by simp [Automaton.pre, merges])

omit [Fintype S] in
/-- If the images of the odd pair under words of length at most d cannot be
two-coloured with opposite endpoints on every edge, each odd mass has cost at most d. -/
theorem odd_pair_changes_of_orbit (A : Automaton Q S) (u : Q → ℕ) {x y : Q}
    (different : x ≠ y) (odd_states : ∀ q, u q % 2 ≠ 0 ↔ q = x ∨ q = y) (d : ℕ)
    (orbit : ∀ colour : Q → Bool, ∃ v : List S, v.length ≤ d ∧
      colour (A.act x v) = colour (A.act y v)) (T : Finset Q) :
    ∃ v : List S, v.length ≤ d ∧ (∑ q ∈ A.pre T v, u q) % 2 = 0 := by
  obtain ⟨v, length_v, same⟩ := orbit (fun q => decide (q ∈ T))
  have side : A.act x v ∈ T ↔ A.act y v ∈ T := by
    by_cases hx : A.act x v ∈ T <;> by_cases hy : A.act y v ∈ T <;> simp_all
  exact ⟨v, length_v, even_mass_of_pair u different odd_states _ (by simpa [Automaton.pre] using side)⟩

/-- A non-bipartite orbit graph of short images of the two odd states suffices. -/
theorem reset_of_short_odd_orbit (A : Automaton Q S) (sync : A.Synchronizing)
    (p : S → ℝ) (hp : IsLetterWeights p) (u : Q → ℕ) (positive : ∀ q, 0 < u q)
    (stationary : A.IsStationary p (fun q => (u q : ℝ))) (q₀ : Q) {x y : Q}
    (different : x ≠ y) (odd_states : ∀ q, u q % 2 ≠ 0 ↔ q = x ∨ q = y)
    (d : ℕ) (orbit : ∀ colour : Q → Bool, ∃ v : List S, v.length ≤ d ∧
      colour (A.act x v) = colour (A.act y v))
    (mass : (∑ q, u q) - u q₀ ≤ 2 * (Fintype.card Q - 1))
    (size : 2^(d + 2) ≤ Fintype.card Q + 1) :
    ∃ w, A.IsReset w ∧ w.length ≤ (Fintype.card Q - 1)^2 := by
  let n := Fintype.card Q
  have room : d + 2 ≤ n := by
    have growing := Nat.lt_two_pow_self (n := d + 2)
    change 2^(d+2) ≤ n+1 at size
    omega
  have bound := rt_le_parity A sync p hp u positive stationary q₀ (n-1) d (d+2) mass
    (by omega) room (fun T _ => odd_pair_changes_of_orbit A u different odd_states d orbit T)
  apply minLen_le_iff.mp
  apply bound.trans
  apply Nat.cast_le.mpr
  change (n-1) * (n-(d+2)+d) + (2^(d+2)-2) ≤ (n-1)^2
  change 2^(d+2) ≤ n+1 at size
  have eq : n - (d+2) + d = n-2 := by omega
  have next : n-1 = (n-2)+1 := by omega
  rw [eq, next, pow_two, Nat.mul_add, Nat.mul_one]
  omega

/-- In particular, a word merging the two odd states creates a loop. -/
theorem reset_of_short_odd_pair (A : Automaton Q S) (sync : A.Synchronizing)
    (p : S → ℝ) (hp : IsLetterWeights p) (u : Q → ℕ) (positive : ∀ q, 0 < u q)
    (stationary : A.IsStationary p (fun q => (u q : ℝ))) (q₀ : Q) {x y : Q}
    (different : x ≠ y) (odd_states : ∀ q, u q % 2 ≠ 0 ↔ q = x ∨ q = y)
    (v : List S) (merges : A.act x v = A.act y v)
    (mass : (∑ q, u q) - u q₀ ≤ 2 * (Fintype.card Q - 1))
    (size : 2^(v.length + 2) ≤ Fintype.card Q + 1) :
    ∃ w, A.IsReset w ∧ w.length ≤ (Fintype.card Q - 1)^2 :=
  reset_of_short_odd_orbit A sync p hp u positive stationary q₀ different odd_states v.length
    (fun colour => ⟨v, le_rfl, congrArg colour merges⟩) mass size

/-- A letter cycling through the two odd states and a third one gives an
odd triangle using the empty word, that letter, and its square. -/
theorem reset_of_odd_three_cycle (A : Automaton Q S) (sync : A.Synchronizing)
    (p : S → ℝ) (hp : IsLetterWeights p) (u : Q → ℕ) (positive : ∀ q, 0 < u q)
    (stationary : A.IsStationary p (fun q => (u q : ℝ))) (q₀ : Q) {x y s : Q}
    (different : x ≠ y) (odd_states : ∀ q, u q % 2 ≠ 0 ↔ q = x ∨ q = y)
    (b : S) (xs : A.step x b = s) (sy : A.step s b = y) (yx : A.step y b = x)
    (mass : (∑ q, u q) - u q₀ ≤ 2 * (Fintype.card Q - 1)) (size : 15 ≤ Fintype.card Q) :
    ∃ w, A.IsReset w ∧ w.length ≤ (Fintype.card Q - 1)^2 := by
  apply reset_of_short_odd_orbit A sync p hp u positive stationary q₀ different odd_states 2 _ mass
    (by norm_num; omega)
  intro colour
  by_cases xy : colour x = colour y
  · exact ⟨[], by simp, xy⟩
  by_cases sx : colour s = colour x
  · exact ⟨[b], by simp, by simpa [Automaton.act, xs, yx] using sx⟩
  have ys : colour y = colour s := by
    cases hx : colour x <;> cases hy : colour y <;> cases hs : colour s <;> simp_all
  exact ⟨[b, b], by simp, by simpa [Automaton.act, xs, yx, sy] using ys⟩

end CernyBounds
