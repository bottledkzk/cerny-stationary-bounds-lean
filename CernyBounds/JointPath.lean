import CernyBounds.Parity

namespace CernyBounds

open CernyQE

variable {Q S : Type*} [Fintype Q] [DecidableEq Q]

/-- Consecutive inverse images certified by actual words. A last one-unit
gain is allowed when it reaches the full mass. -/
inductive JointPath (A : Automaton Q S) (mass : Finset Q → ℕ) (total limit : ℕ) :
    Finset Q → Prop where
  | done : JointPath A mass total limit Finset.univ
  | step {T : Finset Q} (w : List S) (proper : mass T < total)
      (short : w.length ≤ limit) (gain : min total (mass T + 2) ≤ mass (A.pre T w))
      (tail : JointPath A mass total limit (A.pre T w)) : JointPath A mass total limit T

/-- Concatenating the certified blocks from left to right in reverse order
maps all states into the initial set. The ceiling counts the remaining blocks. -/
theorem JointPath.realize {A : Automaton Q S} {mass : Finset Q → ℕ} {total limit : ℕ}
    {T : Finset Q} (path : JointPath A mass total limit T) :
    ∃ v : List S, A.pre T v = Finset.univ ∧
      v.length ≤ ((total - mass T + 1) / 2) * limit := by
  induction path with
  | done => exact ⟨[], by ext q; simp, Nat.zero_le _⟩
  | @step T w proper short gain _ ih =>
    obtain ⟨v, covers, cost⟩ := ih
    have blocks : (total - mass (A.pre T w) + 1) / 2 + 1 ≤ (total - mass T + 1) / 2 := by
      by_cases last : total ≤ mass T + 2
      · rw [Nat.min_eq_left last] at gain
        omega
      · rw [Nat.min_eq_right (by omega)] at gain
        omega
    refine ⟨v ++ w, by simpa only [A.pre_append] using covers, ?_⟩
    calc
      (v ++ w).length ≤ ((total - mass (A.pre T w) + 1) / 2) * limit + limit := by
        simpa only [List.length_append] using Nat.add_le_add cost short
      _ = (((total - mass (A.pre T w) + 1) / 2) + 1) * limit := by simp [Nat.add_mul]
      _ ≤ _ := Nat.mul_le_mul_right limit blocks

/-- A one-letter fibre and one compatible chain suffice for the Černý bound. -/
theorem reset_of_joint_path (A : Automaton Q S) (mass : Finset Q → ℕ)
    (total n : ℕ) (hn : 2 ≤ n) (q : Q) (b : S)
    (seed : total ≤ mass (A.pre {q} [b]) + 2 * (n - 2))
    (path : JointPath A mass total n (A.pre {q} [b])) :
    ∃ v : List S, A.IsReset v ∧ v.length ≤ (n - 1)^2 := by
  obtain ⟨v, covers, cost⟩ := path.realize
  have blocks : (total - mass (A.pre {q} [b]) + 1) / 2 ≤ n - 2 := by omega
  have short := cost.trans (Nat.mul_le_mul_right n blocks)
  refine ⟨v ++ [b], ⟨q, fun z => ?_⟩, ?_⟩
  · have inside : z ∈ A.pre {q} (v ++ [b]) := by rw [A.pre_append, covers]; simp
    simpa using inside
  · have arith (k : ℕ) : k * (k + 2) + 1 = (k + 1)^2 := by ring
    have id := arith (n - 2)
    rw [show n-2+2 = n by omega, show n-2+1 = n-1 by omega] at id
    simp only [List.length_append, List.length_singleton]
    omega

/-- In configuration III a duplicated x and an omitted y translate, after
giving x an extra unit, to the difference between s and y. -/
def bonusMass (x : Q) (T : Finset Q) : ℕ := T.card + if x ∈ T then 1 else 0

theorem bonus_pre_defect (A : Automaton Q S) (a : S) (x y s : Q)
    (xs : A.step x a = s) (T : Finset Q)
    (defect : (A.pre T [a]).card + (if y ∈ T then 1 else 0) =
      T.card + (if x ∈ T then 1 else 0)) :
    bonusMass x (A.pre T [a]) + (if y ∈ T then 1 else 0) =
      bonusMass x T + (if s ∈ T then 1 else 0) := by
  simp only [bonusMass, A.mem_pre, Automaton.act_singleton, xs]
  omega

namespace PathObstruction

def automaton : Automaton (Fin 8) Bool where
  step q b := if b then ![0,2,1,3,6,5,6,2] q else ![2,0,3,4,5,4,7,7] q

def mass (T : Finset (Fin 8)) : ℕ := ∑ q ∈ T, if q.val < 2 then 1 else 2

private def maxMass (T : Finset (Fin 8)) : ℕ → ℕ
  | 0 => mass T
  | k+1 => max (mass T)
      (max (maxMass (automaton.pre T [false]) k) (maxMass (automaton.pre T [true]) k))

private theorem bounded (w : List Bool) (T : Finset (Fin 8)) (k : ℕ) (short : w.length ≤ k) :
    mass (automaton.pre T w) ≤ maxMass T k := by
  induction w using List.reverseRecOn generalizing T k with
  | nil => cases k <;> simp [maxMass]
  | append_singleton v b ih =>
    cases k with
    | zero => simp at short
    | succ k =>
      have hv : v.length ≤ k := by simpa using short
      rw [automaton.pre_append]
      have upper := ih (automaton.pre T [b]) k hv
      cases b
      · exact upper.trans ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
      · exact upper.trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The fibre of 7 under the first letter has mass four. Nine is the first
length at which any inverse word achieves mass at least six. -/
theorem two_gain_nine :
    automaton.pre {7} [false] = {6, 7} ∧ mass {6,7} = 4 ∧
    (∀ w : List Bool, w.length ≤ 8 → mass (automaton.pre {6,7} w) ≤ 5) ∧
    ∃ w : List Bool, w.length = 9 ∧ 6 ≤ mass (automaton.pre {6,7} w) := by
  refine ⟨by decide, by decide, fun w hw => (bounded w {6,7} 8 hw).trans ?_, ?_⟩
  · decide
  · exact ⟨[true,false,false,true,false,false,false,false,true], by decide, by decide⟩

end PathObstruction

end CernyBounds
