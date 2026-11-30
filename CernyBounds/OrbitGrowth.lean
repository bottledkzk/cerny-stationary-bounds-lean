import CernyBounds.Parity

namespace CernyBounds

open CernyQE

/-- Equal values on all short image pairs propagate from the common endpoint of
the one-letter pairs to every endpoint reached within the same radius. -/
theorem constant_on_pair_orbit {Q S V : Type*} (A : Automaton Q S) (x y : Q) (r : ℕ)
    (anchor : ∀ b, A.step x b = x ∨ A.step y b = x) (f : Q → V)
    (edges : ∀ w : List S, w.length ≤ r → f (A.act x w) = f (A.act y w))
    (v : List S) (length_v : v.length ≤ r) :
    f (A.act x v) = f x ∧ f (A.act y v) = f x := by
  induction v with
  | nil => exact ⟨rfl, (edges [] (by simp)).symm⟩
  | cons b v ih =>
    have old := (ih (by simpa using Nat.le_trans (Nat.le_succ _) length_v)).1
    have eq := edges (b :: v) length_v
    simp only [Automaton.act_cons] at eq ⊢
    rcases anchor b with hx | hy
    · rw [hx] at eq ⊢
      exact ⟨old, eq.symm.trans old⟩
    · rw [hy] at eq ⊢
      exact ⟨eq.trans old, old⟩

private theorem same_flip (a b c d : Bool) (ab : a ≠ b) (cd : c ≠ d) :
    decide (a = c) = decide (b = d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- If the pair covers all states by radius r, the image graph has a
monochromatic edge in every two-colouring by radius r+1. -/
theorem odd_orbit_of_cover {Q S : Type*} (A : Automaton Q S) (sync : A.Synchronizing)
    (x y : Q) (r : ℕ) (anchor : ∀ b, A.step x b = x ∨ A.step y b = x)
    (cover : ∀ q, ∃ v : List S, v.length ≤ r ∧ (A.act x v = q ∨ A.act y v = q))
    (colour : Q → Bool) :
    ∃ v : List S, v.length ≤ r + 1 ∧ colour (A.act x v) = colour (A.act y v) := by
  by_contra! separate
  have propagates (b : S) (q t : Q) (h : colour q ≠ colour t) :
      colour (A.step q b) ≠ colour (A.step t b) := by
    let agrees := fun z => decide (colour (A.step z b) = colour z)
    have edges (v : List S) (hv : v.length ≤ r) : agrees (A.act x v) = agrees (A.act y v) := by
      have next := separate (v ++ [b]) (by simp; omega)
      simp only [Automaton.act_append, Automaton.act_cons, Automaton.act_nil] at next
      exact same_flip _ _ _ _ next (separate v (by omega))
    have uniform (z : Q) : agrees z = agrees x := by
      obtain ⟨v, hv, hx | hy⟩ := cover z
      · exact hx ▸ (constant_on_pair_orbit A x y r anchor agrees edges v hv).1
      · exact hy ▸ (constant_on_pair_orbit A x y r anchor agrees edges v hv).2
    have eq := (uniform q).trans (uniform t).symm
    dsimp [agrees] at eq
    cases hq : colour q <;> cases ht : colour t <;>
      cases hqb : colour (A.step q b) <;> cases htb : colour (A.step t b) <;> simp_all
  have words (v : List S) : ∀ q t, colour q ≠ colour t → colour (A.act q v) ≠ colour (A.act t v) := by
    induction v with
    | nil => exact fun _ _ h => h
    | cons b v ih => exact fun q t h => ih _ _ (propagates b q t h)
  obtain ⟨w, z, reset⟩ := sync
  have opposite := words w x y (separate [] (by simp))
  exact opposite (congrArg colour ((reset x).trans (reset y).symm))

/-- Incoming stationary mass bounds the mass of one colour on a reached set.
One fair letter flips the colours, and the other uniformly preserves or flips
them. Only the inclusions into the selected colour are needed. -/
theorem half_mass_on_side {Q : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q Bool)
    (u : Q → ℝ) (nonneg : ∀ q, 0 ≤ u q)
    (stationary : A.IsStationary (fun _ => 1/2) u) (V T : Finset Q)
    (first : ∀ q ∈ V, q ∉ T → A.step q false ∈ T)
    (second : (∀ q ∈ V, q ∈ T → A.step q true ∈ T) ∨
              (∀ q ∈ V, q ∉ T → A.step q true ∈ T)) :
    wt u V ≤ 2 * wt u T := by
  classical
  let inside := V.filter (· ∈ T)
  let outside := V.filter (· ∉ T)
  have split : wt u inside + wt u outside = wt u V :=
    Finset.sum_filter_add_sum_filter_not V (· ∈ T) u
  have mono {K L : Finset Q} (sub : K ⊆ L) : wt u K ≤ wt u L :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => nonneg q)
  have enter (b) (P : Q → Prop) [DecidablePred P]
      (lands : ∀ q ∈ V, P q → A.step q b ∈ T) :
      wt u (V.filter P) ≤ wt u (A.pre T [b]) := by
    apply mono
    intro q hq
    obtain ⟨inV, hp⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lands q inV hp⟩
  have part := eq_2_1_core A (fun _ => 1/2) u stationary T
  have total := part.1.trans part.2
  rw [Fintype.sum_bool] at total
  have outA : wt u outside ≤ wt u (A.pre T [false]) := enter false (· ∉ T) first
  rcases second with keep | flip
  · have inB : wt u inside ≤ wt u (A.pre T [true]) := enter true (· ∈ T) keep
    linarith
  · have outB : wt u outside ≤ wt u (A.pre T [true]) := enter true (· ∉ T) flip
    have inT : wt u inside ≤ wt u T := mono (fun _ h => (Finset.mem_filter.mp h).2)
    linarith

end CernyBounds
