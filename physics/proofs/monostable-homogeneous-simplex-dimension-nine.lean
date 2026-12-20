import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

-- ===== from Monostable9/PositiveDefinite.lean =====
namespace Monostable9

/-- Safe entry access into a matrix represented as List (List Int). -/
def matGet (M : List (List Int)) (i j : Nat) : Int :=
  (M.getD i []).getD j 0

/-- Check that M is symmetric on 0..n-1. -/
def isSymMat (n : Nat) (M : List (List Int)) : Bool :=
  (List.range n).all (fun i =>
    (List.range n).all (fun j => matGet M i j == matGet M j i))

/-- One Bareiss step matrix S of size n × n. -/
def bareissNextMat (n : Nat) (prev : Int) (M : List (List Int)) : List (List Int) :=
  let piv := matGet M 0 0
  (List.range n).map (fun i =>
    (List.range n).map (fun j =>
      (piv * matGet M (i + 1) (j + 1) - matGet M (i + 1) 0 * matGet M 0 (j + 1)) / prev))

/-- Check that the Bareiss step divisions are exact and piv > 0, prev > 0. -/
def bareissStepOk (n : Nat) (prev : Int) (M : List (List Int)) (S : List (List Int)) : Bool :=
  decide (0 < prev) &&
  decide (0 < matGet M 0 0) &&
  (List.range n).all (fun i =>
    (List.range n).all (fun j =>
      matGet S i j * prev ==
        matGet M 0 0 * matGet M (i + 1) (j + 1) - matGet M (i + 1) 0 * matGet M 0 (j + 1)))

/-- Recursive fraction-free Bareiss positive-definiteness checker. -/
def bareissCheck : Nat → Int → List (List Int) → Bool
  | 0, _, _ => true
  | n + 1, prev, M =>
    let S := bareissNextMat n prev M
    bareissStepOk n prev M S && bareissCheck n (matGet M 0 0) S

/-- Quadratic form ∑ i, ∑ j, M_{i,j} * x_i * x_j over ℝ. -/
def quadForm (n : Nat) (M : List (List Int)) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (matGet M i.val j.val : ℝ) * x i * x j

lemma isSymMat_eq {n : Nat} {M : List (List Int)} (hs : isSymMat n M = true)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    matGet M i j = matGet M j i := by
  simp only [isSymMat, List.all_eq_true, List.mem_range, beq_iff_eq] at hs
  exact hs i hi j hj

lemma bareissStepOk_spec {n : Nat} {prev : Int} {M S : List (List Int)}
    (hok : bareissStepOk n prev M S = true) :
    0 < prev ∧ 0 < matGet M 0 0 ∧
      ∀ i j, i < n → j < n →
        matGet S i j * prev =
          matGet M 0 0 * matGet M (i + 1) (j + 1) - matGet M (i + 1) 0 * matGet M 0 (j + 1) := by
  simp only [bareissStepOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at hok
  exact ⟨hok.1.1, hok.1.2, fun i j hi hj => hok.2 i hi j hj⟩

lemma bareissStepOk_sym {n : Nat} {prev : Int} {M S : List (List Int)}
    (hsym : ∀ i j, i < n + 1 → j < n + 1 → matGet M i j = matGet M j i)
    (hok : bareissStepOk n prev M S = true) :
    ∀ i j, i < n → j < n → matGet S i j = matGet S j i := by
  obtain ⟨hprev, _, hmul⟩ := bareissStepOk_spec hok
  intro i j hi hj
  have h1 := hmul i j hi hj
  have h2 := hmul j i hj hi
  have hsym_ij := hsym (i + 1) (j + 1) (by omega) (by omega)
  have hsym_i0 := hsym (i + 1) 0 (by omega) (by omega)
  have hsym_j0 := hsym (j + 1) 0 (by omega) (by omega)
  have heq : matGet S i j * prev = matGet S j i * prev := by
    rw [h1, h2, hsym_ij, hsym_i0, hsym_j0]; ring
  exact Int.eq_of_mul_eq_mul_right (by omega) heq

lemma quadForm_schur {n : Nat} {prev : Int} {M S : List (List Int)}
    (hsym : ∀ i j, i < n + 1 → j < n + 1 → matGet M i j = matGet M j i)
    (hok : bareissStepOk n prev M S = true)
    (x : Fin (n + 1) → ℝ) :
    (matGet M 0 0 : ℝ) * quadForm (n + 1) M x =
      ((matGet M 0 0 : ℝ) * x 0 + ∑ j : Fin n, (matGet M 0 (j.val + 1) : ℝ) * x j.succ) ^ 2 +
      (prev : ℝ) * quadForm n S (fun i => x i.succ) := by
  obtain ⟨_, _, hmul⟩ := bareissStepOk_spec hok
  have hQ : quadForm (n + 1) M x =
      (matGet M 0 0 : ℝ) * x 0 * x 0 +
      2 * x 0 * (∑ j : Fin n, (matGet M 0 (j.val + 1) : ℝ) * x j.succ) +
      ∑ i : Fin n, ∑ j : Fin n, (matGet M (i.val + 1) (j.val + 1) : ℝ) * x i.succ * x j.succ := by
    unfold quadForm
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrow : ∑ i : Fin n, ∑ j : Fin (n + 1), (matGet M i.succ.val j.val : ℝ) * x i.succ * x j =
        (∑ i : Fin n, (matGet M 0 (i.val + 1) : ℝ) * x i.succ) * x 0 +
        ∑ i : Fin n, ∑ j : Fin n, (matGet M (i.val + 1) (j.val + 1) : ℝ) * x i.succ * x j.succ := by
      simp_rw [Fin.sum_univ_succ, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs := hsym (i.val + 1) 0 (by omega) (by omega)
      simp only [Fin.val_succ, Fin.val_zero, hs]
    rw [hrow]
    have h0 : ∑ j : Fin n, (matGet M 0 j.succ.val : ℝ) * x 0 * x j.succ =
        x 0 * ∑ j : Fin n, (matGet M 0 (j.val + 1) : ℝ) * x j.succ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ]; ring
    simp only [Fin.val_zero]
    rw [h0]
    ring
  have hS : (prev : ℝ) * quadForm n S (fun i => x i.succ) =
      (matGet M 0 0 : ℝ) *
        (∑ i : Fin n, ∑ j : Fin n, (matGet M (i.val + 1) (j.val + 1) : ℝ) * x i.succ * x j.succ) -
      (∑ j : Fin n, (matGet M 0 (j.val + 1) : ℝ) * x j.succ) ^ 2 := by
    unfold quadForm
    rw [Finset.mul_sum]
    have hterm : ∀ i : Fin n, (prev : ℝ) * ∑ j : Fin n, (matGet S i.val j.val : ℝ) * x i.succ * x j.succ =
        ∑ j : Fin n, ((matGet M 0 0 : ℝ) * (matGet M (i.val + 1) (j.val + 1) : ℝ) -
          (matGet M 0 (i.val + 1) : ℝ) * (matGet M 0 (j.val + 1) : ℝ)) * x i.succ * x j.succ := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hm := hmul i.val j.val i.isLt j.isLt
      have hs := hsym (i.val + 1) 0 (by omega) (by omega)
      rw [hs] at hm
      have hmr : (matGet S i.val j.val : ℝ) * (prev : ℝ) =
          (matGet M 0 0 : ℝ) * (matGet M (i.val + 1) (j.val + 1) : ℝ) -
          (matGet M 0 (i.val + 1) : ℝ) * (matGet M 0 (j.val + 1) : ℝ) := by
        exact_mod_cast hm
      calc (prev : ℝ) * ((matGet S i.val j.val : ℝ) * x i.succ * x j.succ)
          = ((matGet S i.val j.val : ℝ) * (prev : ℝ)) * x i.succ * x j.succ := by ring
        _ = _ := by rw [hmr]
    simp_rw [hterm]
    have hsplit : ∀ i : Fin n,
        ∑ j : Fin n, ((matGet M 0 0 : ℝ) * (matGet M (i.val + 1) (j.val + 1) : ℝ) -
          (matGet M 0 (i.val + 1) : ℝ) * (matGet M 0 (j.val + 1) : ℝ)) * x i.succ * x j.succ =
        (matGet M 0 0 : ℝ) * (∑ j : Fin n, (matGet M (i.val + 1) (j.val + 1) : ℝ) * x i.succ * x j.succ) -
        ((matGet M 0 (i.val + 1) : ℝ) * x i.succ) * (∑ j : Fin n, (matGet M 0 (j.val + 1) : ℝ) * x j.succ) := by
      intro i
      have : ∀ j : Fin n, ((matGet M 0 0 : ℝ) * (matGet M (i.val + 1) (j.val + 1) : ℝ) -
          (matGet M 0 (i.val + 1) : ℝ) * (matGet M 0 (j.val + 1) : ℝ)) * x i.succ * x j.succ =
          (matGet M 0 0 : ℝ) * ((matGet M (i.val + 1) (j.val + 1) : ℝ) * x i.succ * x j.succ) -
          ((matGet M 0 (i.val + 1) : ℝ) * x i.succ) * ((matGet M 0 (j.val + 1) : ℝ) * x j.succ) := by
        intro j; ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hQ, hS]
  ring

theorem bareissCheck_sound : ∀ (n : Nat) (prev : Int) (M : List (List Int)),
    (∀ i j, i < n → j < n → matGet M i j = matGet M j i) →
    bareissCheck n prev M = true →
    ∀ (x : Fin n → ℝ), 0 ≤ quadForm n M x ∧ (quadForm n M x = 0 → ∀ i, x i = 0)
  | 0, _, _, _, _, x => by
    refine ⟨by simp [quadForm], fun _ i => Fin.elim0 i⟩
  | n + 1, prev, M, hsym, hchk, x => by
    simp only [bareissCheck, Bool.and_eq_true] at hchk
    obtain ⟨hok, hrec⟩ := hchk
    obtain ⟨hprev, hpiv, _⟩ := bareissStepOk_spec hok
    have hprevR : (0 : ℝ) < (prev : ℝ) := by exact_mod_cast hprev
    have hpivR : (0 : ℝ) < (matGet M 0 0 : ℝ) := by exact_mod_cast hpiv
    have hsymS := bareissStepOk_sym hsym hok
    have ⟨hS_nonneg, hS_zero⟩ := bareissCheck_sound n (matGet M 0 0) (bareissNextMat n prev M) hsymS hrec (fun i => x i.succ)
    have hid := quadForm_schur hsym hok x
    set L : ℝ := (matGet M 0 0 : ℝ) * x 0 + ∑ j : Fin n, (matGet M 0 (j.val + 1) : ℝ) * x j.succ
    have hprod_nonneg : 0 ≤ (matGet M 0 0 : ℝ) * quadForm (n + 1) M x := by
      rw [hid]
      have h1 : 0 ≤ L ^ 2 := sq_nonneg L
      have h2 : 0 ≤ (prev : ℝ) * quadForm n (bareissNextMat n prev M) (fun i => x i.succ) :=
        mul_nonneg (le_of_lt hprevR) hS_nonneg
      linarith
    have hQ_nonneg : 0 ≤ quadForm (n + 1) M x := by
      nlinarith
    refine ⟨hQ_nonneg, fun hQz => ?_⟩
    have hprod_zero : L ^ 2 + (prev : ℝ) * quadForm n (bareissNextMat n prev M) (fun i => x i.succ) = 0 := by
      rw [← hid, hQz, mul_zero]
    have hL2_nonneg : 0 ≤ L ^ 2 := sq_nonneg L
    have hS_term_nonneg : 0 ≤ (prev : ℝ) * quadForm n (bareissNextMat n prev M) (fun i => x i.succ) :=
      mul_nonneg (le_of_lt hprevR) hS_nonneg
    have hL2_zero : L ^ 2 = 0 := by linarith
    have hS_term_zero : (prev : ℝ) * quadForm n (bareissNextMat n prev M) (fun i => x i.succ) = 0 := by linarith
    have hS_zero' : quadForm n (bareissNextMat n prev M) (fun i => x i.succ) = 0 := by
      rcases mul_eq_zero.mp hS_term_zero with h | h
      · linarith
      · exact h
    have hx_tail : ∀ i : Fin n, x i.succ = 0 := hS_zero hS_zero'
    have hL_zero : L = 0 := sq_eq_zero_iff.mp hL2_zero
    have hx0 : x 0 = 0 := by
      have hsum0 : ∑ j : Fin n, (matGet M 0 (j.val + 1) : ℝ) * x j.succ = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hx_tail j, mul_zero]
      have : (matGet M 0 0 : ℝ) * x 0 = 0 := by
        have : L = (matGet M 0 0 : ℝ) * x 0 + 0 := by rw [← hsum0]
        linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    intro i
    refine Fin.cases hx0 hx_tail i

end Monostable9

-- ===== from Monostable9/TreeBase.lean =====
namespace Monostable9

mutual
  inductive RTree : Type where
    | node (children : RForest) : RTree
    deriving DecidableEq, Repr
  inductive RForest : Type where
    | nil : RForest
    | cons (hd : RTree) (tl : RForest) : RForest
    deriving DecidableEq, Repr
end

mutual
  def RTree.size : RTree → Nat
    | .node cs => 1 + cs.size
  def RForest.size : RForest → Nat
    | .nil => 0
    | .cons c cs => c.size + cs.size
end

mutual
  def RTree.parentsOf : RTree → Nat → Nat → List Nat
    | .node cs, startId, parentId =>
      let myId := startId + cs.size
      cs.parentsOf startId myId ++ [parentId]
  def RForest.parentsOf : RForest → Nat → Nat → List Nat
    | .nil, _, _ => []
    | .cons c cs, startId, parentId =>
      c.parentsOf startId parentId ++ cs.parentsOf (startId + c.size) parentId
end

def RTree.toParents (t : RTree) : List Nat :=
  (t.parentsOf 0 (t.size - 1)).dropLast

/-- Structurally recursive on `fuel` so the Lean kernel reduces it directly! -/
def genChildrenAux (table : List (List RTree)) : Nat → Nat → Nat → Nat → List RForest
  | 0, rem, _, _ => if rem == 0 then [.nil] else []
  | fuel + 1, 0, _, _ => [.nil]
  | fuel + 1, rem, minSz, minIdx =>
    let sizes := (List.range (rem + 1)).filter (fun sz => minSz ≤ sz && 1 ≤ sz)
    sizes.flatMap (fun sz =>
      let ts := table.getD sz []
      let start := if sz == minSz then minIdx else 0
      (List.range ts.length).flatMap (fun idx =>
        if idx < start then []
        else
          let t := ts.getD idx (.node .nil)
          (genChildrenAux table fuel (rem - sz) sz idx).map (fun rest => .cons t rest)))

def buildTreeTable : Nat → List (List RTree)
  | 0 => [[]]
  | n + 1 =>
    let prev := buildTreeTable n
    let trees := (genChildrenAux prev n n 1 0).map RTree.node
    prev ++ [trees]

def allCanonTrees (n : Nat) : List RTree :=
  (buildTreeTable n).getD n []

def treeMatEntry (parents : List Nat) (y : List Int) (a b : Nat) : Int :=
  (List.range 9).foldl (fun acc k =>
    let yk := y.getD k 0
    let pk := parents.getD k 9
    let diag := if a == k && b == k then 2 * yk else 0
    let off := if pk < 9 then
        (if a == k && b == pk then -yk else 0) + (if a == pk && b == k then -yk else 0)
      else
        (if a == k then yk else 0) + (if b == k then yk else 0)
    acc + diag + off) 0

def treeMatrix (parents : List Nat) (y : List Int) : List (List Int) :=
  (List.range 9).map (fun a => (List.range 9).map (fun b => treeMatEntry parents y a b))

def checkTreeCert (t : RTree) (y : List Int) : Bool :=
  let p := t.toParents
  y.length == 9 && p.length == 9 && y.all (fun v => decide (0 ≤ v)) &&
  bareissCheck 9 1 (treeMatrix p y)

end Monostable9

-- ===== from Monostable9/Certs0.lean =====
namespace Monostable9

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def certsSlice_0 : List (List Int) := [
  [1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 2, 2],
  [1, 1, 1, 1, 1, 1, 2, 2, 2],
  [1, 1, 1, 1, 1, 1, 2, 3, 1],
  [1, 1, 1, 1, 1, 2, 1, 2, 1],
  [1, 1, 1, 1, 1, 2, 2, 2, 2],
  [1, 1, 1, 1, 1, 2, 2, 3, 2],
  [1, 1, 1, 1, 1, 3, 3, 7, 3],
  [1, 1, 1, 1, 1, 3, 5, 6, 2],
  [1, 1, 1, 1, 2, 1, 2, 2, 1],
  [1, 1, 1, 1, 2, 1, 2, 3, 1],
  [1, 1, 1, 1, 3, 3, 3, 3, 4],
  [1, 1, 1, 1, 3, 3, 3, 5, 3],
  [1, 1, 1, 1, 2, 3, 3, 6, 3],
  [1, 1, 1, 1, 2, 2, 5, 6, 2],
  [1, 1, 1, 1, 3, 4, 3, 4, 3],
  [1, 1, 1, 1, 2, 2, 2, 7, 2],
  [1, 1, 1, 1, 2, 2, 4, 6, 2],
  [1, 1, 1, 1, 2, 2, 6, 6, 2],
  [1, 1, 1, 1, 2, 4, 5, 5, 2],
  [1, 1, 1, 2, 1, 2, 1, 2, 1],
  [1, 1, 1, 2, 1, 2, 2, 2, 2],
  [1, 1, 1, 3, 2, 3, 3, 5, 3],
  [1, 1, 1, 3, 1, 3, 3, 6, 2],
  [1, 1, 1, 2, 1, 2, 4, 5, 2],
  [1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 3, 3, 2, 3, 5, 2],
  [1, 1, 1, 3, 4, 2, 3, 4, 2],
  [1, 1, 1, 3, 3, 3, 3, 3, 3],
  [1, 1, 1, 3, 3, 3, 3, 5, 3],
  [1, 1, 1, 2, 2, 2, 2, 6, 3],
  [1, 1, 1, 2, 2, 2, 4, 5, 2],
  [1, 1, 1, 2, 2, 4, 2, 4, 3],
  [1, 1, 1, 2, 2, 2, 2, 7, 2],
  [1, 1, 1, 2, 2, 2, 4, 6, 2],
  [1, 1, 1, 2, 2, 2, 5, 5, 2],
  [1, 1, 1, 2, 2, 4, 5, 5, 2],
  [1, 1, 1, 2, 4, 2, 2, 5, 2],
  [1, 1, 1, 2, 3, 2, 4, 5, 2],
  [1, 1, 1, 2, 2, 2, 2, 7, 2],
  [1, 1, 1, 2, 2, 2, 4, 7, 2],
  [1, 1, 1, 2, 2, 2, 5, 6, 2],
  [1, 1, 1, 2, 2, 3, 5, 5, 2],
  [1, 1, 1, 2, 4, 2, 4, 6, 2],
  [1, 1, 1, 2, 2, 2, 6, 5, 2],
  [1, 1, 1, 3, 3, 6, 12, 9, 3],
  [1, 1, 1, 3, 3, 9, 11, 9, 3],
  [2, 2, 2, 6, 12, 17, 20, 16, 5],
  [1, 1, 2, 1, 2, 1, 1, 1, 1],
  [1, 1, 3, 2, 3, 2, 3, 5, 2],
  [1, 1, 3, 1, 3, 3, 3, 3, 3],
  [1, 1, 2, 1, 2, 2, 3, 4, 3],
  [1, 1, 2, 1, 2, 2, 2, 6, 2],
  [1, 1, 2, 1, 2, 2, 4, 5, 2],
  [1, 1, 2, 1, 2, 4, 2, 4, 2],
  [1, 1, 2, 1, 2, 2, 2, 6, 2],
  [1, 1, 2, 1, 2, 2, 4, 6, 2],
  [1, 1, 2, 1, 2, 2, 5, 5, 2],
  [1, 1, 2, 1, 2, 4, 5, 5, 2],
  [1, 1, 3, 3, 2, 3, 3, 3, 3],
  [1, 1, 2, 2, 2, 2, 3, 4, 2],
  [1, 1, 2, 2, 2, 2, 2, 5, 2],
  [1, 1, 2, 2, 2, 2, 4, 5, 2],
  [1, 1, 3, 4, 2, 2, 2, 2, 2],
  [1, 1, 2, 4, 2, 2, 2, 4, 2],
  [1, 1, 2, 3, 2, 2, 2, 5, 2],
  [1, 1, 4, 6, 3, 4, 8, 9, 3],
  [1, 1, 3, 3, 3, 3, 3, 3, 3],
  [1, 1, 2, 2, 2, 2, 2, 4, 3],
  [1, 1, 2, 2, 2, 2, 2, 6, 2],
  [1, 1, 2, 2, 2, 2, 4, 5, 2],
  [1, 1, 2, 2, 2, 4, 2, 4, 2],
  [1, 1, 2, 2, 2, 2, 2, 6, 2],
  [1, 1, 2, 2, 2, 2, 4, 6, 2],
  [1, 1, 3, 3, 4, 4, 10, 10, 3],
  [1, 1, 3, 3, 3, 7, 10, 9, 3],
  [1, 1, 2, 2, 3, 2, 2, 5, 2],
  [1, 1, 2, 2, 3, 2, 4, 4, 2],
  [1, 1, 2, 2, 2, 2, 2, 7, 2],
  [1, 1, 2, 2, 2, 2, 4, 6, 2],
  [1, 1, 3, 4, 4, 4, 10, 11, 3],
  [1, 1, 3, 3, 3, 7, 9, 10, 3],
  [1, 1, 3, 4, 7, 4, 7, 11, 3],
  [1, 1, 3, 3, 3, 3, 12, 10, 3],
  [1, 1, 3, 3, 3, 6, 11, 9, 3],
  [1, 1, 2, 3, 3, 9, 10, 8, 3],
  [2, 2, 4, 6, 11, 16, 19, 15, 5],
  [1, 1, 2, 3, 2, 3, 2, 3, 2],
  [1, 1, 2, 3, 2, 2, 2, 6, 2],
  [1, 1, 2, 3, 2, 2, 4, 5, 2]
]

theorem check_slice_0 :
    (((allCanonTrees 10).drop 0).take 90).length = certsSlice_0.length ∧
    (List.zipWith checkTreeCert (((allCanonTrees 10).drop 0).take 90) certsSlice_0).all id = true := by
  decide

end Monostable9

-- ===== from Monostable9/Certs1.lean =====
namespace Monostable9

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def certsSlice_1 : List (List Int) := [
  [1, 1, 4, 5, 4, 4, 10, 9, 3],
  [1, 1, 4, 5, 3, 6, 9, 8, 3],
  [1, 1, 2, 2, 4, 2, 2, 4, 2],
  [1, 1, 4, 4, 8, 4, 7, 8, 3],
  [1, 1, 4, 7, 7, 4, 7, 7, 3],
  [1, 1, 2, 2, 2, 2, 2, 7, 2],
  [1, 1, 4, 4, 4, 4, 7, 13, 3],
  [1, 1, 4, 4, 4, 4, 9, 12, 3],
  [1, 1, 3, 3, 3, 6, 8, 11, 3],
  [1, 1, 4, 4, 6, 4, 6, 12, 3],
  [1, 1, 3, 3, 3, 3, 11, 11, 3],
  [1, 1, 3, 3, 3, 6, 11, 10, 3],
  [2, 2, 6, 6, 6, 17, 19, 18, 5],
  [1, 1, 3, 3, 6, 8, 9, 8, 2],
  [1, 1, 3, 6, 3, 3, 9, 11, 3],
  [1, 1, 3, 6, 3, 6, 8, 10, 3],
  [1, 1, 3, 3, 3, 3, 13, 9, 3],
  [2, 2, 6, 6, 6, 12, 24, 17, 5],
  [1, 1, 3, 3, 3, 8, 11, 8, 2],
  [1, 1, 3, 3, 5, 8, 11, 7, 2],
  [1, 1, 3, 6, 3, 6, 11, 8, 2],
  [1, 1, 3, 3, 3, 10, 10, 7, 2],
  [1, 1, 3, 3, 5, 10, 10, 7, 2],
  [1, 1, 5, 5, 15, 18, 18, 13, 4],
  [1, 1, 5, 9, 14, 17, 17, 12, 4],
  [1, 3, 2, 3, 2, 3, 2, 3, 2],
  [1, 3, 1, 3, 1, 3, 3, 3, 3],
  [1, 3, 1, 3, 1, 2, 3, 4, 2],
  [1, 2, 1, 2, 1, 2, 2, 5, 2],
  [1, 2, 1, 2, 1, 2, 4, 5, 2],
  [1, 3, 1, 3, 3, 2, 3, 3, 2],
  [1, 3, 1, 2, 2, 2, 3, 4, 2],
  [1, 3, 1, 2, 4, 2, 2, 4, 2],
  [1, 2, 1, 3, 3, 3, 3, 3, 3],
  [1, 2, 1, 2, 2, 2, 2, 4, 3],
  [1, 2, 1, 2, 2, 2, 2, 5, 2],
  [1, 2, 1, 2, 2, 2, 4, 5, 2],
  [1, 2, 1, 2, 2, 4, 2, 4, 2],
  [1, 2, 1, 2, 2, 2, 2, 6, 2],
  [1, 2, 1, 2, 2, 2, 4, 5, 2],
  [1, 2, 1, 2, 2, 2, 5, 5, 2],
  [1, 3, 2, 3, 3, 7, 9, 9, 3],
  [1, 2, 1, 2, 3, 2, 2, 5, 2],
  [1, 2, 1, 2, 3, 2, 4, 4, 2],
  [1, 2, 1, 2, 2, 2, 2, 7, 2],
  [1, 2, 1, 2, 2, 2, 4, 6, 2],
  [1, 1, 1, 2, 2, 2, 5, 5, 2],
  [1, 3, 2, 4, 3, 7, 9, 10, 3],
  [1, 3, 2, 4, 7, 4, 7, 10, 3],
  [1, 3, 2, 4, 4, 4, 12, 9, 3],
  [1, 3, 2, 3, 3, 6, 11, 9, 3],
  [2, 5, 3, 6, 6, 18, 20, 16, 5],
  [2, 5, 3, 6, 11, 16, 18, 15, 5],
  [1, 2, 2, 2, 2, 2, 2, 2, 3],
  [1, 2, 2, 2, 2, 2, 3, 4, 2],
  [1, 2, 2, 2, 2, 2, 2, 5, 2],
  [1, 4, 4, 3, 4, 4, 8, 9, 4],
  [1, 2, 2, 2, 2, 3, 2, 3, 2],
  [1, 4, 4, 3, 4, 4, 4, 12, 4],
  [1, 3, 3, 3, 4, 4, 7, 10, 3],
  [1, 3, 3, 3, 4, 4, 10, 9, 3],
  [1, 3, 3, 2, 3, 7, 9, 8, 3],
  [1, 2, 4, 2, 2, 2, 2, 2, 3],
  [1, 4, 7, 3, 4, 4, 5, 7, 4],
  [1, 4, 6, 3, 4, 4, 4, 9, 4],
  [1, 4, 6, 3, 3, 4, 8, 8, 4],
  [1, 2, 3, 1, 2, 3, 2, 3, 2],
  [1, 4, 6, 3, 4, 4, 4, 11, 4],
  [1, 4, 5, 2, 4, 4, 7, 9, 3],
  [1, 4, 5, 2, 4, 4, 9, 8, 3],
  [1, 3, 5, 2, 3, 7, 9, 8, 3],
  [1, 2, 2, 2, 2, 2, 2, 2, 2],
  [1, 2, 2, 2, 2, 2, 2, 4, 2],
  [1, 2, 2, 2, 2, 2, 2, 5, 2],
  [1, 2, 2, 2, 2, 2, 4, 4, 2],
  [1, 2, 2, 3, 2, 2, 2, 3, 2],
  [1, 2, 2, 3, 2, 2, 2, 4, 2],
  [1, 2, 2, 3, 2, 2, 4, 4, 2],
  [1, 2, 2, 4, 2, 2, 2, 4, 2],
  [1, 4, 4, 8, 3, 4, 7, 7, 3],
  [1, 4, 6, 7, 3, 4, 6, 7, 3],
  [1, 2, 2, 2, 2, 2, 2, 2, 3],
  [1, 4, 4, 4, 4, 4, 4, 8, 5],
  [1, 4, 4, 4, 4, 4, 4, 11, 4],
  [1, 4, 4, 4, 4, 3, 7, 9, 4],
  [1, 4, 4, 4, 4, 7, 4, 7, 4],
  [1, 4, 4, 4, 4, 4, 4, 13, 4],
  [1, 4, 4, 4, 4, 3, 7, 11, 3],
  [1, 3, 3, 3, 3, 3, 10, 10, 3],
  [1, 3, 3, 3, 3, 6, 9, 9, 3]
]

theorem check_slice_1 :
    (((allCanonTrees 10).drop 90).take 90).length = certsSlice_1.length ∧
    (List.zipWith checkTreeCert (((allCanonTrees 10).drop 90).take 90) certsSlice_1).all id = true := by
  decide

end Monostable9

-- ===== from Monostable9/Certs2.lean =====
namespace Monostable9

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def certsSlice_2 : List (List Int) := [
  [1, 4, 4, 4, 7, 4, 4, 10, 4],
  [1, 4, 4, 4, 6, 3, 7, 9, 3],
  [1, 4, 4, 4, 4, 4, 4, 14, 3],
  [1, 3, 3, 4, 4, 3, 7, 12, 3],
  [1, 3, 3, 3, 3, 3, 9, 11, 3],
  [1, 3, 3, 3, 3, 6, 9, 10, 3],
  [1, 3, 3, 3, 6, 3, 6, 11, 3],
  [1, 3, 3, 3, 3, 3, 12, 10, 3],
  [1, 5, 5, 6, 6, 12, 22, 18, 5],
  [1, 3, 3, 3, 3, 8, 10, 8, 2],
  [1, 2, 2, 3, 5, 8, 9, 8, 2],
  [1, 4, 4, 7, 4, 7, 4, 7, 4],
  [1, 4, 4, 6, 4, 4, 4, 11, 3],
  [1, 4, 4, 6, 4, 3, 6, 10, 3],
  [1, 3, 4, 5, 3, 3, 9, 9, 3],
  [1, 3, 4, 5, 3, 6, 8, 8, 3],
  [1, 3, 4, 4, 9, 4, 4, 9, 3],
  [1, 3, 4, 4, 8, 3, 7, 8, 3],
  [1, 3, 3, 6, 7, 3, 6, 7, 3],
  [1, 3, 4, 4, 4, 4, 4, 15, 3],
  [1, 3, 4, 4, 4, 3, 6, 13, 3],
  [1, 3, 3, 3, 3, 3, 9, 12, 3],
  [1, 5, 7, 7, 6, 12, 16, 22, 5],
  [1, 3, 3, 3, 6, 3, 6, 12, 3],
  [1, 2, 3, 3, 3, 3, 11, 11, 2],
  [1, 2, 3, 3, 3, 6, 10, 10, 2],
  [1, 2, 3, 3, 3, 8, 9, 9, 2],
  [1, 2, 3, 3, 5, 8, 9, 8, 2],
  [1, 2, 3, 6, 3, 3, 8, 11, 2],
  [1, 2, 3, 6, 3, 6, 8, 10, 2],
  [1, 2, 3, 3, 3, 3, 13, 9, 2],
  [1, 2, 3, 3, 3, 6, 12, 9, 2],
  [1, 2, 3, 3, 3, 8, 11, 8, 2],
  [1, 2, 3, 3, 5, 7, 10, 7, 2],
  [1, 2, 3, 5, 3, 5, 11, 8, 2],
  [1, 2, 3, 3, 3, 10, 10, 7, 2],
  [1, 2, 3, 2, 5, 9, 10, 7, 2],
  [1, 2, 2, 2, 7, 9, 9, 6, 2],
  [1, 2, 2, 4, 7, 8, 9, 6, 2],
  [1, 4, 6, 4, 6, 4, 4, 9, 3],
  [1, 4, 6, 4, 6, 3, 7, 8, 3],
  [1, 4, 5, 4, 4, 4, 4, 12, 3],
  [1, 4, 5, 3, 3, 3, 6, 11, 3],
  [1, 4, 5, 3, 3, 3, 9, 10, 3],
  [1, 4, 4, 3, 3, 6, 8, 9, 2],
  [1, 4, 5, 3, 6, 3, 6, 10, 3],
  [1, 4, 4, 3, 3, 3, 11, 9, 2],
  [1, 3, 4, 3, 3, 6, 10, 8, 2],
  [1, 3, 4, 3, 3, 8, 9, 7, 2],
  [1, 3, 3, 3, 5, 7, 9, 7, 2],
  [1, 4, 4, 8, 4, 4, 4, 10, 3],
  [1, 4, 4, 7, 4, 3, 6, 9, 3],
  [1, 3, 3, 7, 3, 3, 9, 8, 3],
  [1, 3, 3, 6, 3, 6, 8, 7, 2],
  [1, 3, 6, 7, 4, 4, 4, 9, 3],
  [1, 3, 6, 6, 3, 3, 6, 8, 3],
  [1, 3, 6, 6, 3, 3, 8, 7, 2],
  [1, 3, 6, 5, 3, 6, 8, 7, 2],
  [1, 4, 4, 4, 4, 4, 4, 15, 3],
  [1, 3, 3, 3, 3, 3, 6, 13, 3],
  [1, 3, 3, 3, 3, 3, 8, 12, 2],
  [1, 3, 3, 3, 3, 6, 8, 11, 2],
  [1, 3, 3, 3, 6, 3, 6, 12, 2],
  [1, 3, 3, 3, 3, 3, 10, 11, 2],
  [1, 3, 3, 3, 3, 6, 10, 10, 2],
  [1, 3, 3, 3, 3, 8, 9, 9, 2],
  [1, 3, 3, 3, 5, 7, 8, 9, 2],
  [1, 3, 3, 6, 3, 3, 8, 11, 2],
  [1, 3, 3, 5, 3, 6, 7, 10, 2],
  [1, 3, 3, 3, 3, 3, 12, 10, 2],
  [1, 3, 3, 3, 3, 5, 11, 9, 2],
  [1, 3, 3, 3, 3, 8, 10, 8, 2],
  [1, 3, 3, 3, 5, 7, 10, 8, 2],
  [1, 3, 3, 5, 3, 5, 10, 8, 2],
  [1, 3, 3, 3, 3, 10, 10, 8, 2],
  [1, 3, 3, 3, 5, 9, 9, 7, 2],
  [1, 5, 5, 5, 14, 17, 17, 13, 3],
  [1, 5, 5, 9, 13, 16, 16, 13, 3],
  [1, 3, 6, 3, 6, 3, 6, 11, 2],
  [1, 3, 5, 3, 3, 3, 10, 10, 2],
  [1, 3, 5, 3, 3, 5, 9, 9, 2],
  [1, 3, 5, 3, 3, 8, 8, 8, 2],
  [1, 3, 5, 3, 5, 7, 8, 8, 2],
  [1, 3, 3, 8, 3, 3, 8, 10, 2],
  [1, 3, 3, 7, 3, 6, 7, 9, 2],
  [1, 3, 5, 6, 3, 5, 6, 8, 2],
  [1, 3, 3, 3, 3, 3, 14, 9, 2],
  [1, 3, 3, 3, 3, 5, 13, 8, 2],
  [1, 3, 3, 3, 3, 7, 12, 7, 2],
  [2, 10, 10, 10, 19, 26, 41, 26, 6]
]

theorem check_slice_2 :
    (((allCanonTrees 10).drop 180).take 90).length = certsSlice_2.length ∧
    (List.zipWith checkTreeCert (((allCanonTrees 10).drop 180).take 90) certsSlice_2).all id = true := by
  decide

end Monostable9

-- ===== from Monostable9/Certs3.lean =====
namespace Monostable9

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def certsSlice_3 : List (List Int) := [
  [1, 3, 3, 5, 3, 5, 12, 7, 2],
  [2, 10, 10, 10, 10, 35, 41, 26, 6],
  [1, 5, 5, 5, 9, 17, 21, 13, 3],
  [1, 5, 5, 5, 13, 16, 19, 12, 3],
  [1, 5, 5, 9, 13, 15, 18, 12, 3],
  [2, 11, 18, 10, 10, 26, 41, 26, 6],
  [1, 5, 9, 5, 10, 13, 20, 13, 3],
  [1, 5, 5, 5, 5, 22, 20, 13, 3],
  [1, 5, 5, 5, 9, 21, 19, 12, 3],
  [1, 5, 5, 5, 13, 20, 18, 11, 3],
  [1, 5, 5, 9, 12, 18, 17, 11, 3],
  [1, 5, 9, 5, 9, 19, 18, 11, 3],
  [1, 5, 5, 5, 17, 18, 17, 11, 3],
  [1, 4, 5, 8, 16, 17, 16, 10, 3],
  [2, 8, 8, 22, 28, 31, 28, 18, 5],
  [3, 17, 30, 42, 53, 59, 54, 34, 9],
  [1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 2, 1],
  [2, 1, 2, 1, 2, 2, 2, 2, 3],
  [2, 1, 2, 1, 2, 2, 2, 4, 2],
  [2, 1, 2, 1, 2, 2, 2, 5, 2],
  [2, 1, 2, 1, 2, 2, 4, 4, 2],
  [2, 1, 2, 1, 2, 3, 2, 3, 2],
  [2, 1, 2, 1, 2, 2, 2, 6, 2],
  [2, 1, 2, 1, 2, 2, 4, 5, 2],
  [2, 1, 2, 1, 2, 2, 5, 4, 2],
  [3, 2, 3, 2, 3, 7, 9, 8, 3],
  [1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 2, 2, 1],
  [1, 1, 1, 2, 1, 1, 1, 1, 1],
  [1, 1, 1, 2, 1, 1, 1, 2, 1],
  [3, 1, 2, 3, 1, 2, 2, 4, 2],
  [5, 2, 4, 6, 2, 4, 7, 7, 3],
  [2, 1, 2, 2, 2, 2, 2, 2, 3],
  [2, 1, 2, 2, 2, 2, 2, 4, 3],
  [2, 1, 2, 2, 2, 2, 2, 5, 2],
  [1, 1, 2, 2, 2, 2, 4, 4, 2],
  [2, 1, 2, 2, 2, 3, 2, 3, 2],
  [1, 1, 2, 2, 2, 2, 2, 6, 2],
  [1, 1, 2, 2, 2, 2, 4, 5, 2],
  [1, 1, 2, 2, 2, 2, 5, 5, 2],
  [1, 1, 1, 1, 2, 3, 5, 4, 2],
  [1, 1, 2, 2, 3, 2, 2, 4, 2],
  [1, 1, 2, 2, 3, 2, 3, 4, 2],
  [1, 1, 2, 2, 2, 2, 2, 6, 2],
  [1, 1, 1, 2, 2, 2, 3, 6, 2],
  [2, 2, 3, 4, 4, 4, 9, 10, 3],
  [4, 3, 5, 7, 7, 13, 17, 18, 6],
  [2, 2, 3, 4, 7, 4, 7, 10, 3],
  [4, 3, 5, 7, 7, 7, 23, 18, 6],
  [4, 3, 5, 7, 6, 12, 21, 17, 5],
  [4, 3, 4, 6, 6, 17, 20, 15, 5],
  [7, 5, 8, 11, 21, 30, 34, 26, 8],
  [1, 1, 2, 3, 2, 3, 2, 3, 2],
  [1, 1, 2, 3, 2, 2, 2, 5, 2],
  [1, 1, 2, 3, 2, 2, 3, 5, 2],
  [5, 3, 8, 9, 7, 7, 19, 16, 6],
  [4, 3, 7, 9, 6, 13, 17, 15, 5],
  [1, 1, 2, 2, 4, 2, 2, 4, 2],
  [1, 1, 2, 2, 4, 2, 4, 3, 2],
  [5, 3, 7, 13, 13, 7, 13, 13, 6],
  [1, 1, 2, 2, 2, 2, 2, 7, 2],
  [2, 2, 4, 4, 4, 4, 7, 12, 3],
  [4, 3, 7, 7, 7, 7, 18, 21, 6],
  [4, 3, 6, 6, 7, 13, 16, 20, 5],
  [4, 3, 7, 7, 12, 7, 12, 21, 5],
  [4, 3, 6, 7, 7, 7, 22, 19, 5],
  [4, 3, 6, 6, 6, 12, 20, 18, 5],
  [7, 5, 11, 11, 11, 32, 35, 30, 8],
  [7, 4, 10, 11, 21, 29, 32, 28, 8],
  [4, 3, 7, 11, 7, 7, 17, 19, 5],
  [4, 3, 7, 11, 6, 12, 15, 18, 5],
  [4, 3, 7, 7, 7, 7, 25, 17, 5],
  [7, 5, 12, 12, 12, 22, 43, 30, 8],
  [7, 4, 11, 11, 11, 30, 40, 28, 8],
  [3, 2, 6, 6, 11, 15, 20, 14, 4],
  [7, 4, 11, 20, 11, 20, 40, 28, 8],
  [13, 8, 21, 21, 21, 75, 74, 51, 15],
  [2, 1, 3, 3, 5, 9, 9, 6, 2],
  [2, 1, 3, 3, 7, 9, 9, 6, 2],
  [5, 4, 9, 18, 26, 31, 30, 21, 6],
  [1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 2, 1],
  [1, 1, 1, 1, 2, 1, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 2, 2, 1]
]

theorem check_slice_3 :
    (((allCanonTrees 10).drop 270).take 90).length = certsSlice_3.length ∧
    (List.zipWith checkTreeCert (((allCanonTrees 10).drop 270).take 90) certsSlice_3).all id = true := by
  decide

end Monostable9

-- ===== from Monostable9/Certs4.lean =====
namespace Monostable9

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def certsSlice_4 : List (List Int) := [
  [1, 1, 1, 1, 1, 2, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 1, 3, 1],
  [6, 6, 5, 6, 8, 8, 15, 20, 7],
  [5, 5, 5, 6, 8, 8, 20, 17, 6],
  [3, 3, 2, 3, 3, 7, 9, 8, 3],
  [3, 3, 3, 4, 6, 4, 4, 8, 4],
  [6, 6, 5, 8, 11, 8, 15, 15, 7],
  [3, 3, 3, 4, 4, 4, 4, 12, 4],
  [5, 5, 5, 7, 7, 8, 14, 21, 6],
  [5, 5, 4, 7, 7, 7, 19, 19, 6],
  [2, 2, 2, 3, 3, 7, 8, 9, 3],
  [5, 5, 4, 8, 13, 8, 13, 19, 6],
  [2, 2, 2, 4, 4, 4, 11, 9, 3],
  [4, 4, 4, 7, 7, 12, 21, 16, 5],
  [4, 4, 4, 6, 6, 17, 19, 14, 5],
  [7, 7, 6, 11, 21, 30, 33, 25, 8],
  [1, 2, 1, 1, 2, 1, 1, 2, 1],
  [4, 6, 3, 4, 4, 4, 4, 4, 5],
  [1, 1, 1, 1, 1, 1, 1, 2, 1],
  [4, 5, 3, 4, 4, 4, 4, 9, 4],
  [3, 5, 2, 3, 3, 4, 8, 8, 4],
  [1, 1, 1, 1, 1, 2, 1, 2, 1],
  [3, 5, 2, 3, 4, 4, 4, 10, 4],
  [7, 9, 4, 6, 8, 8, 14, 18, 7],
  [3, 4, 2, 3, 4, 4, 9, 8, 3],
  [3, 4, 2, 2, 3, 7, 9, 7, 3],
  [3, 5, 2, 4, 5, 4, 4, 8, 4],
  [2, 2, 1, 2, 2, 2, 4, 3, 2],
  [7, 9, 5, 8, 8, 8, 8, 22, 7],
  [3, 4, 2, 4, 4, 4, 7, 10, 3],
  [3, 4, 2, 3, 4, 4, 9, 9, 3],
  [6, 8, 4, 6, 7, 13, 16, 16, 5],
  [3, 4, 2, 4, 6, 4, 6, 9, 3],
  [6, 8, 4, 7, 7, 7, 21, 16, 5],
  [5, 7, 4, 6, 6, 12, 20, 15, 5],
  [19, 26, 12, 23, 23, 62, 67, 51, 17],
  [9, 12, 6, 11, 21, 29, 31, 24, 8],
  [1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 2, 2, 1],
  [1, 1, 1, 1, 1, 2, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 1, 3, 1],
  [2, 2, 2, 2, 2, 2, 4, 5, 2],
  [3, 3, 3, 3, 4, 4, 10, 8, 3],
  [3, 3, 3, 3, 3, 7, 9, 8, 3],
  [1, 1, 2, 1, 1, 1, 1, 1, 1],
  [1, 1, 2, 1, 1, 1, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 2, 2, 1],
  [2, 2, 3, 2, 2, 3, 2, 3, 2],
  [2, 2, 3, 2, 2, 2, 2, 5, 2],
  [3, 4, 5, 3, 4, 4, 7, 9, 3],
  [3, 4, 5, 3, 4, 4, 9, 8, 3],
  [5, 7, 9, 5, 7, 13, 16, 14, 5],
  [1, 1, 2, 1, 1, 1, 1, 1, 1],
  [1, 1, 2, 1, 1, 1, 1, 2, 1],
  [1, 1, 2, 1, 1, 1, 1, 2, 1],
  [1, 1, 2, 1, 1, 1, 2, 2, 1],
  [4, 4, 7, 3, 4, 5, 4, 5, 3],
  [4, 4, 7, 3, 4, 4, 4, 9, 3],
  [7, 7, 13, 5, 7, 7, 13, 16, 6],
  [6, 6, 12, 5, 7, 7, 17, 14, 5],
  [22, 22, 42, 17, 24, 46, 58, 50, 18],
  [1, 2, 2, 1, 1, 1, 1, 1, 1],
  [4, 7, 7, 3, 3, 3, 4, 6, 3],
  [1, 2, 2, 1, 1, 1, 1, 2, 1],
  [7, 12, 12, 5, 5, 7, 13, 13, 6],
  [4, 6, 6, 3, 4, 5, 4, 5, 3],
  [7, 12, 12, 5, 7, 7, 7, 17, 6],
  [7, 11, 11, 5, 6, 7, 12, 15, 5],
  [12, 20, 20, 8, 12, 12, 30, 25, 9],
  [11, 19, 19, 8, 12, 22, 27, 23, 9],
  [1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 1, 1, 1, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 2, 2, 1],
  [1, 1, 1, 1, 1, 2, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 1, 3, 1],
  [1, 1, 1, 1, 1, 1, 1, 3, 1],
  [1, 1, 1, 1, 1, 1, 2, 2, 1],
  [1, 1, 1, 1, 1, 1, 2, 2, 1],
  [1, 1, 1, 1, 2, 1, 1, 2, 1],
  [1, 1, 1, 1, 2, 1, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 1, 3, 1],
  [1, 1, 1, 1, 1, 1, 1, 3, 1],
  [1, 1, 1, 1, 1, 1, 2, 3, 1],
  [1, 1, 1, 1, 1, 1, 2, 3, 1],
  [2, 2, 2, 1, 3, 1, 3, 6, 1],
  [2, 2, 2, 1, 1, 1, 5, 5, 1]
]

theorem check_slice_4 :
    (((allCanonTrees 10).drop 360).take 90).length = certsSlice_4.length ∧
    (List.zipWith checkTreeCert (((allCanonTrees 10).drop 360).take 90) certsSlice_4).all id = true := by
  decide

end Monostable9

-- ===== from Monostable9/Certs5.lean =====
namespace Monostable9

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def certsSlice_5 : List (List Int) := [
  [3, 3, 3, 2, 2, 5, 9, 10, 2],
  [1, 1, 1, 1, 1, 3, 4, 5, 1],
  [1, 1, 1, 1, 2, 3, 4, 4, 1],
  [1, 1, 1, 2, 1, 2, 1, 2, 1],
  [1, 1, 1, 2, 1, 1, 1, 3, 1],
  [1, 1, 1, 1, 1, 1, 1, 3, 1],
  [1, 1, 1, 1, 1, 1, 2, 2, 1],
  [1, 1, 1, 1, 1, 1, 2, 2, 1],
  [1, 1, 1, 1, 2, 1, 1, 2, 1],
  [1, 1, 1, 1, 2, 1, 1, 2, 1],
  [2, 2, 1, 3, 4, 1, 3, 4, 1],
  [1, 1, 1, 1, 1, 1, 1, 4, 1],
  [1, 1, 1, 1, 1, 1, 1, 4, 1],
  [1, 1, 1, 1, 1, 1, 2, 3, 1],
  [3, 3, 3, 3, 2, 5, 7, 12, 2],
  [3, 3, 3, 3, 5, 3, 5, 13, 2],
  [3, 3, 3, 3, 3, 3, 10, 12, 2],
  [1, 1, 1, 1, 1, 2, 5, 5, 1],
  [1, 1, 1, 1, 1, 3, 4, 5, 1],
  [1, 1, 1, 1, 2, 3, 4, 5, 1],
  [3, 3, 3, 5, 3, 3, 7, 12, 2],
  [1, 1, 1, 3, 1, 2, 3, 5, 1],
  [1, 1, 1, 1, 1, 1, 6, 5, 1],
  [1, 1, 1, 1, 1, 2, 6, 5, 1],
  [1, 1, 1, 1, 1, 3, 5, 4, 1],
  [1, 1, 1, 1, 2, 3, 5, 4, 1],
  [1, 1, 1, 2, 1, 2, 5, 4, 1],
  [1, 1, 1, 1, 1, 4, 5, 4, 1],
  [1, 1, 1, 1, 2, 4, 5, 4, 1],
  [1, 1, 1, 1, 3, 4, 5, 4, 1],
  [1, 1, 1, 2, 3, 4, 4, 3, 1],
  [1, 1, 2, 1, 2, 1, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 1, 3, 1],
  [1, 1, 1, 1, 1, 1, 1, 3, 1],
  [1, 1, 1, 1, 1, 1, 2, 3, 1],
  [3, 3, 5, 3, 2, 5, 7, 10, 2],
  [3, 3, 5, 3, 5, 3, 5, 11, 2],
  [2, 2, 2, 1, 1, 1, 5, 5, 1],
  [1, 2, 2, 1, 1, 2, 5, 5, 1],
  [1, 2, 2, 1, 1, 3, 4, 4, 1],
  [1, 2, 2, 1, 2, 3, 4, 4, 1],
  [1, 1, 1, 2, 1, 1, 1, 3, 1],
  [1, 1, 1, 2, 1, 1, 1, 2, 1],
  [1, 1, 1, 2, 1, 1, 2, 2, 1],
  [3, 3, 3, 7, 2, 5, 7, 8, 2],
  [1, 1, 1, 2, 1, 1, 1, 3, 1],
  [3, 3, 5, 7, 3, 3, 5, 9, 2],
  [2, 1, 3, 3, 1, 1, 4, 4, 1],
  [1, 1, 3, 3, 1, 2, 3, 4, 1],
  [1, 1, 1, 1, 1, 1, 1, 4, 1],
  [3, 3, 3, 3, 3, 3, 5, 15, 2],
  [3, 3, 3, 3, 3, 3, 7, 14, 2],
  [1, 1, 1, 1, 1, 2, 3, 6, 1],
  [1, 1, 1, 1, 3, 1, 3, 7, 1],
  [3, 3, 3, 3, 3, 3, 10, 12, 2],
  [2, 3, 3, 3, 2, 5, 9, 11, 2],
  [1, 1, 1, 1, 1, 3, 4, 5, 1],
  [2, 3, 3, 2, 4, 7, 8, 10, 2],
  [1, 1, 1, 3, 1, 1, 4, 6, 1],
  [3, 3, 3, 5, 2, 5, 7, 11, 2],
  [1, 1, 1, 1, 1, 1, 6, 5, 1],
  [2, 3, 3, 3, 2, 5, 11, 10, 2],
  [4, 6, 5, 5, 5, 14, 21, 18, 3],
  [1, 1, 1, 1, 2, 3, 5, 4, 1],
  [4, 6, 5, 9, 5, 9, 20, 18, 3],
  [1, 1, 1, 1, 1, 4, 5, 4, 1],
  [4, 6, 5, 4, 9, 17, 18, 16, 3],
  [3, 5, 4, 4, 12, 16, 17, 15, 3],
  [6, 10, 8, 15, 22, 28, 31, 26, 5],
  [1, 1, 3, 1, 3, 1, 3, 6, 1],
  [1, 1, 2, 1, 1, 1, 5, 5, 1],
  [2, 3, 5, 3, 2, 5, 9, 10, 2],
  [4, 6, 9, 5, 5, 14, 16, 18, 3],
  [1, 1, 2, 1, 2, 3, 4, 4, 1],
  [1, 1, 1, 4, 1, 1, 4, 5, 1],
  [2, 3, 3, 7, 2, 5, 7, 10, 2],
  [4, 5, 10, 13, 5, 10, 13, 18, 3],
  [2, 3, 3, 3, 3, 3, 13, 10, 2],
  [4, 5, 5, 5, 5, 9, 25, 18, 3],
  [4, 5, 5, 5, 5, 14, 24, 16, 3],
  [4, 5, 5, 4, 9, 13, 23, 15, 3],
  [4, 5, 5, 9, 5, 9, 24, 16, 3],
  [3, 5, 5, 5, 5, 17, 22, 15, 3],
  [3, 5, 5, 4, 9, 16, 21, 14, 3],
  [12, 19, 16, 16, 46, 58, 75, 49, 9],
  [1, 3, 2, 4, 6, 7, 10, 6, 1],
  [3, 5, 9, 5, 5, 13, 22, 15, 3],
  [6, 9, 17, 8, 16, 23, 39, 26, 5],
  [3, 5, 5, 5, 5, 21, 21, 14, 3]
]

theorem check_slice_5 :
    (((allCanonTrees 10).drop 450).take 90).length = certsSlice_5.length ∧
    (List.zipWith checkTreeCert (((allCanonTrees 10).drop 450).take 90) certsSlice_5).all id = true := by
  decide

end Monostable9

-- ===== from Monostable9/Certs6.lean =====
namespace Monostable9

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def certsSlice_6 : List (List Int) := [
  [6, 9, 9, 8, 16, 37, 37, 24, 4],
  [1, 2, 2, 2, 6, 10, 9, 6, 1],
  [1, 2, 2, 4, 6, 9, 9, 6, 1],
  [1, 2, 4, 2, 4, 9, 9, 6, 1],
  [3, 4, 4, 4, 16, 18, 18, 11, 2],
  [1, 2, 2, 4, 7, 9, 8, 5, 1],
  [1, 2, 2, 6, 7, 8, 8, 5, 1],
  [1, 2, 4, 5, 7, 8, 8, 5, 1],
  [1, 2, 1, 2, 1, 2, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 1, 3, 1],
  [1, 1, 1, 1, 1, 1, 1, 2, 1],
  [1, 1, 1, 1, 1, 1, 2, 2, 1],
  [3, 5, 3, 5, 2, 5, 7, 8, 2],
  [1, 1, 1, 1, 2, 1, 1, 2, 1],
  [1, 1, 1, 1, 2, 1, 1, 2, 1],
  [3, 5, 3, 5, 7, 3, 5, 7, 2],
  [1, 1, 1, 1, 1, 1, 1, 4, 1],
  [3, 5, 3, 3, 3, 3, 5, 13, 2],
  [2, 2, 1, 1, 1, 1, 4, 6, 1],
  [2, 2, 1, 1, 1, 2, 3, 5, 1],
  [2, 2, 1, 1, 3, 1, 3, 6, 1],
  [2, 2, 1, 1, 1, 1, 5, 5, 1],
  [2, 2, 1, 1, 1, 2, 4, 5, 1],
  [2, 2, 1, 1, 1, 3, 4, 4, 1],
  [2, 2, 1, 1, 2, 3, 4, 4, 1],
  [2, 2, 1, 3, 1, 1, 4, 5, 1],
  [2, 2, 1, 2, 1, 2, 3, 5, 1],
  [2, 2, 1, 1, 1, 1, 6, 5, 1],
  [2, 2, 1, 1, 1, 2, 5, 4, 1],
  [2, 2, 1, 1, 1, 3, 5, 4, 1],
  [2, 2, 1, 1, 2, 3, 5, 4, 1],
  [2, 2, 1, 2, 1, 2, 5, 4, 1],
  [7, 6, 5, 5, 5, 17, 19, 14, 3],
  [2, 2, 1, 1, 2, 4, 5, 3, 1],
  [6, 6, 4, 4, 12, 16, 17, 12, 3],
  [12, 10, 7, 14, 21, 28, 31, 22, 4],
  [1, 1, 2, 1, 1, 1, 1, 3, 1],
  [3, 3, 7, 3, 3, 3, 5, 11, 2],
  [2, 2, 3, 1, 1, 1, 4, 5, 1],
  [2, 2, 3, 1, 1, 2, 3, 5, 1],
  [2, 2, 3, 1, 3, 1, 3, 5, 1],
  [2, 2, 3, 1, 1, 1, 5, 4, 1],
  [2, 2, 3, 1, 1, 2, 4, 4, 1],
  [2, 2, 3, 1, 1, 3, 4, 4, 1],
  [2, 2, 3, 1, 2, 3, 4, 3, 1],
  [3, 5, 7, 3, 3, 3, 3, 12, 2],
  [1, 3, 3, 1, 1, 1, 3, 5, 1],
  [3, 5, 6, 3, 3, 3, 7, 9, 2],
  [1, 3, 3, 1, 1, 2, 3, 4, 1],
  [1, 3, 3, 1, 3, 1, 3, 5, 1],
  [1, 3, 3, 1, 1, 1, 5, 4, 1],
  [1, 3, 2, 1, 1, 2, 4, 4, 1],
  [1, 2, 2, 1, 1, 3, 4, 3, 1],
  [1, 2, 2, 1, 2, 3, 4, 3, 1],
  [1, 1, 1, 3, 1, 1, 1, 3, 1],
  [3, 3, 3, 10, 3, 3, 5, 9, 2],
  [3, 3, 3, 9, 3, 3, 7, 8, 2],
  [3, 3, 3, 8, 2, 5, 7, 7, 2],
  [1, 1, 3, 4, 1, 1, 3, 4, 1],
  [3, 3, 5, 8, 3, 3, 7, 7, 2],
  [3, 3, 5, 7, 2, 5, 7, 7, 2],
  [1, 1, 4, 3, 1, 1, 4, 3, 1],
  [1, 1, 4, 3, 1, 2, 3, 3, 1],
  [5, 9, 13, 11, 5, 9, 13, 11, 3],
  [1, 1, 1, 1, 1, 1, 1, 4, 1],
  [3, 3, 3, 3, 3, 3, 5, 15, 2],
  [3, 3, 3, 3, 3, 3, 7, 14, 2],
  [3, 3, 3, 3, 2, 5, 7, 12, 2],
  [3, 3, 3, 3, 5, 3, 5, 14, 2],
  [3, 3, 3, 3, 3, 3, 9, 12, 2],
  [3, 3, 3, 3, 2, 5, 9, 11, 2],
  [6, 6, 6, 5, 5, 14, 16, 20, 3],
  [6, 6, 6, 4, 9, 13, 15, 19, 3],
  [3, 3, 3, 5, 3, 3, 7, 12, 2],
  [3, 3, 3, 5, 3, 5, 7, 11, 2],
  [3, 3, 3, 3, 3, 3, 11, 11, 2],
  [6, 6, 5, 5, 5, 10, 21, 20, 3],
  [6, 6, 5, 5, 5, 13, 19, 18, 3],
  [5, 5, 5, 5, 9, 13, 18, 17, 3],
  [6, 6, 5, 9, 5, 9, 19, 18, 3],
  [5, 5, 5, 5, 5, 17, 18, 17, 3],
  [10, 10, 9, 8, 16, 31, 32, 29, 5],
  [19, 19, 16, 16, 46, 58, 60, 55, 9],
  [9, 9, 8, 15, 22, 28, 29, 26, 4],
  [3, 3, 5, 3, 5, 3, 5, 12, 2],
  [3, 3, 5, 3, 3, 3, 9, 11, 2],
  [6, 6, 9, 5, 5, 9, 17, 20, 3],
  [6, 6, 9, 5, 5, 14, 15, 18, 3],
  [5, 6, 9, 5, 9, 13, 14, 17, 3],
  [3, 3, 3, 7, 3, 3, 7, 11, 2]
]

theorem check_slice_6 :
    (((allCanonTrees 10).drop 540).take 90).length = certsSlice_6.length ∧
    (List.zipWith checkTreeCert (((allCanonTrees 10).drop 540).take 90) certsSlice_6).all id = true := by
  decide

end Monostable9

-- ===== from Monostable9/Certs7.lean =====
namespace Monostable9

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def certsSlice_7 : List (List Int) := [
  [6, 5, 5, 13, 5, 10, 13, 20, 3],
  [6, 5, 9, 12, 5, 9, 12, 18, 3],
  [6, 5, 5, 5, 5, 5, 26, 19, 3],
  [6, 5, 5, 5, 5, 9, 24, 18, 3],
  [5, 5, 5, 5, 5, 13, 22, 16, 3],
  [10, 10, 10, 9, 16, 23, 40, 28, 5],
  [5, 5, 5, 9, 5, 9, 22, 16, 3],
  [10, 10, 9, 9, 9, 32, 39, 28, 5],
  [10, 10, 9, 9, 16, 30, 37, 26, 4],
  [9, 10, 8, 8, 23, 28, 35, 25, 4],
  [2, 3, 2, 4, 6, 7, 9, 6, 1],
  [10, 10, 17, 9, 9, 24, 39, 28, 5],
  [10, 10, 16, 9, 16, 22, 37, 26, 4],
  [19, 17, 17, 17, 17, 77, 73, 52, 9],
  [2, 2, 2, 2, 4, 10, 9, 6, 1],
  [2, 2, 2, 2, 6, 9, 9, 6, 1],
  [2, 2, 2, 4, 6, 9, 8, 6, 1],
  [2, 2, 4, 2, 4, 9, 9, 6, 1],
  [2, 2, 2, 2, 8, 9, 8, 6, 1],
  [2, 2, 2, 4, 7, 8, 8, 5, 1],
  [2, 2, 2, 5, 7, 8, 7, 5, 1],
  [2, 2, 4, 5, 7, 8, 7, 5, 1],
  [3, 5, 3, 5, 3, 3, 7, 11, 2],
  [6, 9, 6, 9, 5, 10, 13, 20, 3],
  [6, 9, 5, 5, 5, 5, 21, 19, 3],
  [6, 9, 5, 5, 5, 9, 20, 18, 3],
  [6, 9, 5, 5, 5, 13, 18, 16, 3],
  [11, 16, 10, 9, 16, 23, 33, 29, 5],
  [6, 9, 5, 9, 5, 9, 18, 16, 3],
  [11, 16, 9, 9, 9, 32, 32, 28, 5],
  [11, 15, 9, 8, 16, 30, 30, 26, 4],
  [6, 8, 4, 4, 12, 15, 15, 13, 2],
  [3, 4, 2, 4, 6, 7, 7, 6, 1],
  [6, 6, 13, 5, 5, 5, 17, 19, 3],
  [6, 6, 13, 5, 5, 9, 16, 18, 3],
  [6, 6, 12, 5, 5, 13, 15, 16, 3],
  [10, 10, 22, 9, 16, 23, 26, 29, 5],
  [5, 10, 12, 5, 5, 5, 17, 18, 3],
  [5, 9, 12, 5, 5, 9, 15, 16, 3],
  [10, 17, 21, 9, 9, 24, 27, 28, 5],
  [10, 17, 20, 9, 16, 23, 25, 26, 4],
  [5, 5, 5, 5, 5, 5, 28, 17, 3],
  [5, 5, 5, 5, 5, 9, 26, 16, 3],
  [10, 10, 10, 9, 9, 24, 46, 27, 5],
  [19, 19, 19, 18, 33, 45, 88, 51, 9],
  [10, 10, 10, 17, 10, 17, 46, 27, 5],
  [10, 10, 9, 9, 9, 31, 43, 25, 4],
  [3, 3, 2, 2, 4, 8, 11, 6, 1],
  [3, 3, 2, 2, 6, 7, 10, 6, 1],
  [5, 5, 4, 8, 11, 14, 20, 11, 2],
  [10, 10, 16, 9, 9, 23, 43, 25, 4],
  [3, 3, 4, 2, 4, 6, 11, 6, 1],
  [5, 5, 5, 5, 5, 20, 22, 12, 2],
  [5, 5, 5, 5, 8, 19, 20, 12, 2],
  [5, 5, 4, 4, 12, 18, 19, 11, 2],
  [2, 2, 2, 4, 5, 8, 9, 5, 1],
  [2, 2, 4, 2, 4, 9, 10, 5, 1],
  [2, 2, 2, 2, 8, 8, 9, 5, 1],
  [2, 2, 2, 4, 7, 8, 9, 5, 1],
  [2, 2, 2, 5, 7, 8, 8, 5, 1],
  [2, 2, 4, 5, 6, 7, 8, 4, 1],
  [10, 16, 10, 16, 10, 16, 43, 25, 4],
  [5, 9, 5, 5, 5, 16, 22, 12, 2],
  [5, 8, 5, 5, 8, 15, 20, 12, 2],
  [3, 4, 2, 2, 6, 7, 10, 5, 1],
  [3, 4, 2, 4, 5, 7, 9, 5, 1],
  [5, 5, 12, 5, 5, 12, 22, 12, 2],
  [5, 5, 12, 5, 8, 11, 20, 12, 2],
  [2, 4, 5, 2, 4, 5, 10, 5, 1],
  [5, 5, 5, 5, 5, 23, 20, 12, 2],
  [2, 2, 2, 2, 4, 11, 10, 5, 1],
  [2, 2, 2, 2, 6, 10, 9, 5, 1],
  [2, 2, 2, 4, 5, 10, 9, 5, 1],
  [2, 2, 4, 2, 4, 10, 9, 5, 1],
  [2, 2, 2, 2, 7, 10, 9, 5, 1],
  [2, 2, 2, 4, 7, 9, 8, 5, 1],
  [2, 2, 2, 5, 7, 9, 8, 4, 1],
  [2, 2, 4, 5, 6, 8, 7, 4, 1],
  [2, 4, 2, 2, 6, 10, 8, 5, 1],
  [2, 4, 2, 4, 5, 9, 8, 5, 1],
  [2, 2, 2, 2, 9, 9, 8, 5, 1],
  [2, 2, 2, 4, 8, 9, 8, 4, 1],
  [2, 2, 2, 5, 8, 8, 7, 4, 1],
  [2, 2, 4, 5, 8, 8, 7, 4, 1],
  [2, 4, 2, 4, 8, 8, 7, 4, 1],
  [2, 2, 2, 7, 8, 8, 7, 4, 1],
  [7, 8, 13, 24, 28, 29, 25, 14, 3],
  [7, 7, 19, 23, 27, 28, 24, 14, 3],
  [8, 13, 18, 22, 25, 26, 23, 13, 3]
]

theorem check_slice_7 :
    (((allCanonTrees 10).drop 630).take 89).length = certsSlice_7.length ∧
    (List.zipWith checkTreeCert (((allCanonTrees 10).drop 630).take 89) certsSlice_7).all id = true := by
  decide

end Monostable9

-- ===== from Monostable9/Certs.lean =====
namespace Monostable9

set_option maxRecDepth 8192

theorem allCanonTrees_10_len : (allCanonTrees 10).length = 719 := by decide

private lemma zipWith_all_exists {α β : Type} {f : α → β → Bool} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) (hall : (List.zipWith f xs ys).all id = true)
    (x : α) (hx : x ∈ xs) : ∃ y, f x y = true := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true, id_eq] at hall
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨b, hall.1⟩
      · exact ih hlen hall.2 hmem

private lemma mem_slice_of_index {α : Type} (xs : List α) (i lo len : Nat)
    (hi : i < xs.length) (hlo : lo ≤ i) (hhi : i < lo + len) :
    xs[i] ∈ (xs.drop lo).take len := by
  have h1 : xs[i] = (xs.drop lo)[i - lo]'(by simp; omega) := by
    simp [List.getElem_drop, Nat.add_sub_of_le hlo]
  have h2 : (xs.drop lo)[i - lo]'(by simp; omega) =
      ((xs.drop lo).take len)[i - lo]'(by simp; omega) := by
    simp [List.getElem_take]
  rw [h1, h2]
  exact List.getElem_mem _

/-- Every one of the 719 canonical rooted trees on 10 vertices has a kernel-verified Bareiss certificate. -/
theorem all_719_certs_valid (t : RTree) (ht : t ∈ allCanonTrees 10) :
    ∃ y : List Int, checkTreeCert t y = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
  have hlen : (allCanonTrees 10).length = 719 := allCanonTrees_10_len
  have hi719 : i < 719 := hlen ▸ hi
  if h0 : i < 90 then
    exact zipWith_all_exists check_slice_0.1 check_slice_0.2 _ (mem_slice_of_index _ i 0 90 hi (by omega) (by omega))
  else
    if h1 : i < 180 then
      exact zipWith_all_exists check_slice_1.1 check_slice_1.2 _ (mem_slice_of_index _ i 90 90 hi (by omega) (by omega))
    else
      if h2 : i < 270 then
        exact zipWith_all_exists check_slice_2.1 check_slice_2.2 _ (mem_slice_of_index _ i 180 90 hi (by omega) (by omega))
      else
        if h3 : i < 360 then
          exact zipWith_all_exists check_slice_3.1 check_slice_3.2 _ (mem_slice_of_index _ i 270 90 hi (by omega) (by omega))
        else
          if h4 : i < 450 then
            exact zipWith_all_exists check_slice_4.1 check_slice_4.2 _ (mem_slice_of_index _ i 360 90 hi (by omega) (by omega))
          else
            if h5 : i < 540 then
              exact zipWith_all_exists check_slice_5.1 check_slice_5.2 _ (mem_slice_of_index _ i 450 90 hi (by omega) (by omega))
            else
              if h6 : i < 630 then
                exact zipWith_all_exists check_slice_6.1 check_slice_6.2 _ (mem_slice_of_index _ i 540 90 hi (by omega) (by omega))
              else
                exact zipWith_all_exists check_slice_7.1 check_slice_7.2 _ (mem_slice_of_index _ i 630 89 hi (by omega) (by omega))

end Monostable9

-- ===== from Monostable9/TreeQuadForm.lean =====
namespace Monostable9

private def treeTerm (parents : List Nat) (y : List Int) (a b k : Nat) : Int :=
  let yk := y.getD k 0
  let pk := parents.getD k 9
  let diag := if a == k && b == k then 2 * yk else 0
  let off := if pk < 9 then
      (if a == k && b == pk then -yk else 0) + (if a == pk && b == k then -yk else 0)
    else
      (if a == k then yk else 0) + (if b == k then yk else 0)
  diag + off

private lemma treeTerm_sym (parents : List Nat) (y : List Int) (a b k : Nat) :
    treeTerm parents y a b k = treeTerm parents y b a k := by
  unfold treeTerm
  have h1 : (a == k && b == k) = (b == k && a == k) := Bool.and_comm _ _
  have h2 : (a == k && b == parents.getD k 9) = (b == parents.getD k 9 && a == k) := Bool.and_comm _ _
  have h3 : (a == parents.getD k 9 && b == k) = (b == k && a == parents.getD k 9) := Bool.and_comm _ _
  by_cases hpk : parents.getD k 9 < 9
  · simp only [hpk, ↓reduceIte, h1, h2, h3]; ring
  · simp only [hpk, ↓reduceIte, h1]; ring

private lemma foldl_add_eq_sum (f : Nat → Int) (n : Nat) :
    ∀ (init : Int), (List.range n).foldl (fun acc k => acc + f k) init = init + ∑ k : Fin n, f k.val := by
  induction n with
  | zero => intro init; simp
  | succ n ih =>
    intro init
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

lemma treeMatEntry_eq_sum (parents : List Nat) (y : List Int) (a b : Nat) :
    treeMatEntry parents y a b = ∑ k : Fin 9, treeTerm parents y a b k.val := by
  have hfun : (fun acc k =>
      let yk := y.getD k 0
      let pk := parents.getD k 9
      let diag := if a == k && b == k then 2 * yk else 0
      let off := if pk < 9 then
          (if a == k && b == pk then -yk else 0) + (if a == pk && b == k then -yk else 0)
        else
          (if a == k then yk else 0) + (if b == k then yk else 0)
      acc + diag + off) = (fun acc k => acc + treeTerm parents y a b k) := by
    funext acc k; unfold treeTerm; dsimp only; ring
  unfold treeMatEntry
  rw [hfun, foldl_add_eq_sum, zero_add]

lemma matGet_treeMatrix (parents : List Nat) (y : List Int) {a b : Nat} (ha : a < 9) (hb : b < 9) :
    matGet (treeMatrix parents y) a b = treeMatEntry parents y a b := by
  unfold matGet treeMatrix
  simp [List.getD_eq_getElem?_getD, ha, hb]

lemma treeMatrix_sym (parents : List Nat) (y : List Int) :
    ∀ a b, a < 9 → b < 9 → matGet (treeMatrix parents y) a b = matGet (treeMatrix parents y) b a := by
  intro a b ha hb
  rw [matGet_treeMatrix parents y ha hb, matGet_treeMatrix parents y hb ha,
      treeMatEntry_eq_sum, treeMatEntry_eq_sum]
  refine Finset.sum_congr rfl fun k _ => treeTerm_sym parents y a b k.val

private lemma fin_beq_eq_decide (a b : Fin 9) : (a.val == b.val) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a.val ≠ b.val := fun heq => h (Fin.ext heq)
    simp [h, hne]

private lemma sum_treeTerm_single (parents : List Nat) (y : List Int) (k : Fin 9)
    (hpk : parents.getD k.val 9 < 10) (x : Fin 10 → ℝ) (hsum : ∑ i : Fin 10, x i = 0) :
    ∑ a : Fin 9, ∑ b : Fin 9, (treeTerm parents y a.val b.val k.val : ℝ) * x a.castSucc * x b.castSucc =
      2 * (y.getD k.val 0 : ℝ) * (x k.castSucc * x k.castSucc - x k.castSucc * x ⟨parents.getD k.val 9, hpk⟩) := by
  have hx9 : x ⟨9, by omega⟩ = -(∑ j : Fin 9, x j.castSucc) := by
    have h1 := Fin.sum_univ_castSucc x
    rw [hsum] at h1
    have : (Fin.last 9 : Fin 10) = ⟨9, by omega⟩ := rfl
    rw [this] at h1
    linarith
  set yk : ℝ := (y.getD k.val 0 : ℝ)
  set pk : Nat := parents.getD k.val 9
  by_cases hlt : pk < 9
  · let pkFin : Fin 9 := ⟨pk, hlt⟩
    have hpk_eq : (⟨pk, hpk⟩ : Fin 10) = pkFin.castSucc := rfl
    rw [hpk_eq]
    have hterm : ∀ a b : Fin 9,
        (treeTerm parents y a.val b.val k.val : ℝ) * x a.castSucc * x b.castSucc =
        (if a = k then if b = k then 2 * yk * x a.castSucc * x b.castSucc else 0 else 0) +
        (if a = k then if b = pkFin then -yk * x a.castSucc * x b.castSucc else 0 else 0) +
        (if a = pkFin then if b = k then -yk * x a.castSucc * x b.castSucc else 0 else 0) := by
      intro a b
      unfold treeTerm
      have hlt' : parents.getD k.val 9 < 9 := hlt
      simp only [hlt', ↓reduceIte]
      have hb1 : (a.val == k.val) = decide (a = k) := fin_beq_eq_decide a k
      have hb2 : (b.val == k.val) = decide (b = k) := fin_beq_eq_decide b k
      have hb3 : (a.val == parents.getD k.val 9) = decide (a = pkFin) := fin_beq_eq_decide a pkFin
      have hb4 : (b.val == parents.getD k.val 9) = decide (b = pkFin) := fin_beq_eq_decide b pkFin
      rw [hb1, hb2, hb3, hb4]
      have hsplit : ∀ (p q r s : Bool) (c : Int), ((if p && q then 2 * c else 0) + ((if p && r then -c else 0) + (if s && q then -c else 0)) : Int) = (if p then if q then 2 * c else 0 else 0) + (if p then if r then -c else 0 else 0) + (if s then if q then -c else 0 else 0) := by intro p q r s c; cases p <;> cases q <;> cases r <;> cases s <;> simp; try ring
      have hcast := congrArg (fun z : Int => (z : ℝ) * x a.castSucc * x b.castSucc) (hsplit (decide (a = k)) (decide (b = k)) (decide (b = pkFin)) (decide (a = pkFin)) (y.getD k.val 0))
      rw [hcast]; simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, yk]
      have hterm3 : ∀ (P Q : Prop) [Decidable P] [Decidable Q] (v : ℝ), ((if decide P then if decide Q then v else 0 else 0) : ℝ) * x a.castSucc * x b.castSucc = if P then if Q then v * x a.castSucc * x b.castSucc else 0 else 0 := by intro P Q _ _ v; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
      simp only [add_mul, apply_ite (Int.cast : Int → ℝ), Int.cast_zero, Int.cast_neg, Int.cast_mul, Int.cast_ofNat, hterm3]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq]
    ring
  · have hpk9 : pk = 9 := by omega
    have hpk_eq : (⟨pk, hpk⟩ : Fin 10) = ⟨9, by omega⟩ := by ext; exact hpk9
    rw [hpk_eq, hx9]
    have hterm : ∀ a b : Fin 9,
        (treeTerm parents y a.val b.val k.val : ℝ) * x a.castSucc * x b.castSucc =
        (if a = k then if b = k then 2 * yk * x a.castSucc * x b.castSucc else 0 else 0) +
        (if a = k then yk * x a.castSucc * x b.castSucc else 0) +
        (if b = k then yk * x a.castSucc * x b.castSucc else 0) := by
      intro a b
      unfold treeTerm
      have hlt' : ¬ parents.getD k.val 9 < 9 := hlt
      simp only [hlt', ↓reduceIte]
      have hb1 : (a.val == k.val) = decide (a = k) := fin_beq_eq_decide a k
      have hb2 : (b.val == k.val) = decide (b = k) := fin_beq_eq_decide b k
      rw [hb1, hb2]
      by_cases hak : a = k <;> by_cases hbk : b = k <;> (simp [hak, hbk, yk]; try ring)
    simp_rw [hterm, Finset.sum_add_distrib]
    have s1 : ∑ a : Fin 9, ∑ b : Fin 9, (if a = k then if b = k then 2 * yk * x a.castSucc * x b.castSucc else 0 else 0) =
        2 * yk * x k.castSucc * x k.castSucc := by
      simp [Finset.sum_ite_eq]
    have s2 : ∑ a : Fin 9, ∑ b : Fin 9, (if a = k then yk * x a.castSucc * x b.castSucc else 0) =
        yk * x k.castSucc * ∑ b : Fin 9, x b.castSucc := by
      have : ∀ a : Fin 9, ∑ b : Fin 9, (if a = k then yk * x a.castSucc * x b.castSucc else 0) =
          if a = k then yk * x a.castSucc * ∑ b : Fin 9, x b.castSucc else 0 := by
        intro a; split_ifs <;> simp [Finset.mul_sum, mul_assoc]
      simp_rw [this]; simp
    have s3 : ∑ a : Fin 9, ∑ b : Fin 9, (if b = k then yk * x a.castSucc * x b.castSucc else 0) =
        yk * x k.castSucc * ∑ a : Fin 9, x a.castSucc := by
      have : ∀ a : Fin 9, ∑ b : Fin 9, (if b = k then yk * x a.castSucc * x b.castSucc else 0) =
          yk * x a.castSucc * x k.castSucc := by
        intro a; simp
      simp_rw [this]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [s1, s2, s3]; ring

lemma quadForm_treeMatrix (parents : List Nat) (y : List Int)
    (hp : ∀ k < 9, parents.getD k 9 < 10) (x : Fin 10 → ℝ) (hsum : ∑ i : Fin 10, x i = 0) :
    quadForm 9 (treeMatrix parents y) (fun i => x i.castSucc) =
      2 * ∑ k : Fin 9, (y.getD k.val 0 : ℝ) *
        (x k.castSucc * x k.castSucc - x k.castSucc * x ⟨parents.getD k.val 9, hp k.val k.isLt⟩) := by
  unfold quadForm
  have h1 : ∀ a b : Fin 9,
      (matGet (treeMatrix parents y) a.val b.val : ℝ) * x a.castSucc * x b.castSucc =
      ∑ k : Fin 9, (treeTerm parents y a.val b.val k.val : ℝ) * x a.castSucc * x b.castSucc := by
    intro a b
    rw [matGet_treeMatrix parents y a.isLt b.isLt, treeMatEntry_eq_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_mul]
  simp_rw [h1]
  calc ∑ a : Fin 9, ∑ b : Fin 9, ∑ k : Fin 9, (treeTerm parents y a.val b.val k.val : ℝ) * x a.castSucc * x b.castSucc
      = ∑ a : Fin 9, ∑ k : Fin 9, ∑ b : Fin 9, (treeTerm parents y a.val b.val k.val : ℝ) * x a.castSucc * x b.castSucc := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ k : Fin 9, ∑ a : Fin 9, ∑ b : Fin 9, (treeTerm parents y a.val b.val k.val : ℝ) * x a.castSucc * x b.castSucc := Finset.sum_comm
    _ = ∑ k : Fin 9, (2 * (y.getD k.val 0 : ℝ) * (x k.castSucc * x k.castSucc - x k.castSucc * x ⟨parents.getD k.val 9, hp k.val k.isLt⟩)) := by
        refine Finset.sum_congr rfl fun k _ => sum_treeTerm_single parents y k (hp k.val k.isLt) x hsum
    _ = 2 * ∑ k : Fin 9, (y.getD k.val 0 : ℝ) * (x k.castSucc * x k.castSucc - x k.castSucc * x ⟨parents.getD k.val 9, hp k.val k.isLt⟩) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring

theorem no_tree_vectors (t : RTree) (ht : t ∈ allCanonTrees 10)
    (htp : ∀ k < 9, t.toParents.getD k 9 < 10)
    (u : Fin 10 → Fin 9 → ℝ)
    (hsum : ∀ c : Fin 9, ∑ i : Fin 10, u i c = 0)
    (hnz : ∃ i : Fin 10, ∃ c : Fin 9, u i c ≠ 0)
    (hineq : ∀ k : Fin 9, ∑ c : Fin 9, u k.castSucc c * u k.castSucc c ≤
      ∑ c : Fin 9, u ⟨t.toParents.getD k.val 9, htp k.val k.isLt⟩ c * u k.castSucc c) : False := by
  obtain ⟨y, hy⟩ := all_719_certs_valid t ht
  simp only [checkTreeCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hy
  obtain ⟨⟨⟨hylen, _⟩, hy_nonneg⟩, hbareiss⟩ := hy
  have hpd := bareissCheck_sound 9 1 (treeMatrix t.toParents y) (treeMatrix_sym t.toParents y) hbareiss
  have hcoord_nonneg : ∀ c : Fin 9, 0 ≤ quadForm 9 (treeMatrix t.toParents y) (fun i => u i.castSucc c) :=
    fun c => (hpd (fun i => u i.castSucc c)).1
  obtain ⟨i0, c0, hi0⟩ := hnz
  have hc0_nz : ∃ j : Fin 9, u j.castSucc c0 ≠ 0 := by
    by_contra hall
    push Not at hall
    have h9 : u ⟨9, by omega⟩ c0 = 0 := by
      have h1 := Fin.sum_univ_castSucc (fun i => u i c0)
      rw [hsum c0] at h1
      have hs0 : ∑ j : Fin 9, u j.castSucc c0 = 0 := Finset.sum_eq_zero fun j _ => hall j
      rw [hs0, zero_add] at h1
      exact h1.symm
    by_cases hlt : i0.val < 9
    · exact hi0 (hall ⟨i0.val, hlt⟩)
    · have : i0 = ⟨9, by omega⟩ := by ext; have := i0.isLt; simp; omega
      rw [this] at hi0; exact hi0 h9
  have hc0_pos : 0 < quadForm 9 (treeMatrix t.toParents y) (fun i => u i.castSucc c0) := by
    have hge := (hpd (fun i => u i.castSucc c0)).1
    have hne : quadForm 9 (treeMatrix t.toParents y) (fun i => u i.castSucc c0) ≠ 0 := by
      intro h0
      obtain ⟨j, hj⟩ := hc0_nz
      exact hj ((hpd (fun i => u i.castSucc c0)).2 h0 j)
    exact lt_of_le_of_ne hge hne.symm
  have hLHS_pos : 0 < ∑ c : Fin 9, quadForm 9 (treeMatrix t.toParents y) (fun i => u i.castSucc c) :=
    Finset.sum_pos' (fun c _ => hcoord_nonneg c) ⟨c0, Finset.mem_univ c0, hc0_pos⟩
  have hLHS_eq : ∑ c : Fin 9, quadForm 9 (treeMatrix t.toParents y) (fun i => u i.castSucc c) =
      2 * ∑ k : Fin 9, (y.getD k.val 0 : ℝ) *
        (∑ c : Fin 9, u k.castSucc c * u k.castSucc c -
         ∑ c : Fin 9, u ⟨t.toParents.getD k.val 9, htp k.val k.isLt⟩ c * u k.castSucc c) := by
    simp_rw [quadForm_treeMatrix t.toParents y htp (fun i => u i _) (hsum _)]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ => by ring
  have hRHS_nonpos : 2 * ∑ k : Fin 9, (y.getD k.val 0 : ℝ) *
      (∑ c : Fin 9, u k.castSucc c * u k.castSucc c -
       ∑ c : Fin 9, u ⟨t.toParents.getD k.val 9, htp k.val k.isLt⟩ c * u k.castSucc c) ≤ 0 := by
    have hsum_le : ∑ k : Fin 9, (y.getD k.val 0 : ℝ) *
        (∑ c : Fin 9, u k.castSucc c * u k.castSucc c -
         ∑ c : Fin 9, u ⟨t.toParents.getD k.val 9, htp k.val k.isLt⟩ c * u k.castSucc c) ≤ 0 := by
      refine Finset.sum_nonpos fun k _ => ?_
      have hyk : (0 : ℝ) ≤ (y.getD k.val 0 : ℝ) := by
        have hmem : y.getD k.val 0 ∈ y := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          exact List.getElem_mem _
        exact_mod_cast hy_nonneg _ hmem
      have hdiff : ∑ c : Fin 9, u k.castSucc c * u k.castSucc c -
          ∑ c : Fin 9, u ⟨t.toParents.getD k.val 9, htp k.val k.isLt⟩ c * u k.castSucc c ≤ 0 := by
        linarith [hineq k]
      exact mul_nonpos_of_nonneg_of_nonpos hyk hdiff
    linarith
  linarith

end Monostable9

-- ===== from Monostable9/TreeIso.lean =====
namespace Monostable9

def RForest.ofList : List RTree → RForest
  | [] => .nil
  | c :: cs => .cons c (RForest.ofList cs)

lemma RForest.size_ofList (cs : List RTree) :
    (RForest.ofList cs).size = (cs.map RTree.size).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [RForest.ofList, RForest.size, ih]

lemma RTree.size_pos (t : RTree) : 1 ≤ t.size := by
  cases t; simp [RTree.size]

lemma buildTreeTable_len (n : Nat) : (buildTreeTable n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [buildTreeTable, ih]

lemma buildTreeTable_getD (n k : Nat) (hk : k ≤ n) :
    (buildTreeTable n).getD k [] = allCanonTrees k := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases hkn : k ≤ n
    · unfold buildTreeTable
      have hlen : (buildTreeTable n).length = n + 1 := buildTreeTable_len n
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      rw [← List.getD_eq_getElem?_getD]
      exact ih hkn
    · have : k = n + 1 := by omega
      subst this; rfl

def treeKey (t : RTree) : Nat × Nat :=
  (t.size, (allCanonTrees t.size).idxOf t)

def keyLe (a b : Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

lemma keyLe_iff (a b : Nat × Nat) :
    keyLe a b = true ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) := by
  simp [keyLe]

lemma keyLe_total (a b : Nat × Nat) : keyLe a b = true ∨ keyLe b a = true := by
  rw [keyLe_iff, keyLe_iff]; omega

lemma keyLe_trans {a b c : Nat × Nat} (h1 : keyLe a b = true) (h2 : keyLe b c = true) :
    keyLe a c = true := by
  rw [keyLe_iff] at *; omega

lemma mem_genChildrenAux (table : List (List RTree)) (bound : Nat)
    (htab : ∀ s, s ≤ bound → table.getD s [] = allCanonTrees s) :
    ∀ (cs : List RTree) (fuel rem minSz minIdx : Nat),
      rem ≤ bound →
      rem ≤ fuel →
      (cs.map RTree.size).sum = rem →
      (∀ c ∈ cs, c ∈ allCanonTrees c.size) →
      (cs.Pairwise (fun a b => keyLe (treeKey a) (treeKey b) = true)) →
      (∀ c ∈ cs, keyLe (minSz, minIdx) (treeKey c) = true) →
      RForest.ofList cs ∈ genChildrenAux table fuel rem minSz minIdx := by
  intro cs
  induction cs with
  | nil =>
    intro fuel rem minSz minIdx _ _ hsum _ _ _
    simp at hsum; subst hsum
    cases fuel <;> simp [genChildrenAux, RForest.ofList]
  | cons c cs ih =>
    intro fuel rem minSz minIdx hbd hfuel hsum hmem hpw hge
    have hc_pos : 1 ≤ c.size := c.size_pos
    have hsum' : c.size + (cs.map RTree.size).sum = rem := by simpa using hsum
    have hrem_pos : 1 ≤ rem := by omega
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases rem with
      | zero => omega
      | succ rem' =>
        simp only [genChildrenAux, List.mem_flatMap]
        have hc_ge := hge c List.mem_cons_self
        rw [keyLe_iff] at hc_ge
        have hc_minSz : minSz ≤ c.size := by simp [treeKey] at hc_ge; omega
        refine ⟨c.size, ?_, ?_⟩
        · simp [List.mem_filter, List.mem_range]; omega
        · have hc_in : c ∈ table.getD c.size [] := by
            rw [htab c.size (by omega)]
            exact hmem c List.mem_cons_self
          set idx := (table.getD c.size []).idxOf c
          have hidx_lt : idx < (table.getD c.size []).length := List.idxOf_lt_length_of_mem hc_in
          have hidx_eq : idx = (allCanonTrees c.size).idxOf c := by
            dsimp only [idx]; rw [htab c.size (by omega)]
          have hget : (table.getD c.size []).getD idx (.node .nil) = c := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
            exact List.getElem_idxOf hidx_lt
          refine ⟨idx, List.mem_range.mpr hidx_lt, ?_⟩
          have hnotlt : ¬ idx < (if c.size == minSz then minIdx else 0) := by
            split_ifs with heq
            · have hsz_eq : c.size = minSz := beq_iff_eq.mp heq
              simp [treeKey, hsz_eq] at hc_ge
              rw [hidx_eq, hsz_eq]; omega
            · omega
          simp only [hnotlt, ↓reduceIte, List.mem_map, RForest.ofList]
          refine ⟨RForest.ofList cs, ?_, by rw [hget]⟩
          rw [List.pairwise_cons] at hpw
          have hbd1 : rem' + 1 - c.size ≤ bound := by omega
          have hfuel1 : rem' + 1 - c.size ≤ fuel := by omega
          have hrem_eq : (cs.map RTree.size).sum = rem' + 1 - c.size := by omega
          refine ih fuel (rem' + 1 - c.size) c.size idx hbd1 hfuel1 hrem_eq
            (fun d hd => hmem d (List.mem_cons_of_mem c hd)) hpw.2 ?_
          intro d hd
          rw [hidx_eq]
          exact hpw.1 d hd

lemma mem_allCanonTrees_of_sorted (n : Nat) (hn : 1 ≤ n) (cs : List RTree)
    (hsum : (cs.map RTree.size).sum = n - 1)
    (hmem : ∀ c ∈ cs, c ∈ allCanonTrees c.size)
    (hpw : cs.Pairwise (fun a b => keyLe (treeKey a) (treeKey b) = true)) :
    RTree.node (RForest.ofList cs) ∈ allCanonTrees n := by
  cases n with
  | zero => omega
  | succ m =>
    have hdef : allCanonTrees (m + 1) = (genChildrenAux (buildTreeTable m) m m 1 0).map RTree.node := by
      change (buildTreeTable m ++ [(genChildrenAux (buildTreeTable m) m m 1 0).map RTree.node]).getD (m + 1) [] = _
      have hlen : (buildTreeTable m).length = m + 1 := buildTreeTable_len m
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp [hlen]
    rw [hdef, List.mem_map]
    refine ⟨RForest.ofList cs, ?_, rfl⟩
    refine mem_genChildrenAux (buildTreeTable m) m (fun s hs => buildTreeTable_getD m s hs)
      cs m m 1 0 (le_refl m) (le_refl m) (by simpa using hsum) hmem hpw ?_
    intro c _
    rw [keyLe_iff]
    have := c.size_pos
    simp [treeKey]; omega

/-- Labeled rooted tree with vertex labels in `Fin 10`. -/
inductive LTree : Type where
  | node (lbl : Fin 10) (ch : List LTree) : LTree

def LTree.root : LTree → Fin 10
  | .node v _ => v

def LTree.erase : LTree → RTree
  | .node _ cs => .node (RForest.ofList (cs.map LTree.erase))

def LTree.postOrder : LTree → List (Fin 10)
  | .node v cs => (cs.flatMap LTree.postOrder) ++ [v]

lemma LTree.postOrder_length (lt : LTree) : lt.postOrder.length = lt.erase.size := by
  match lt with
  | .node v cs =>
    simp only [LTree.postOrder, LTree.erase, RTree.size, RForest.size_ofList, List.length_append,
      List.length_singleton, List.length_flatMap, List.map_map]
    have ih : cs.map (fun c => c.postOrder.length) = cs.map (fun c => c.erase.size) := by
      refine List.map_congr_left fun c hc => ?_
      exact LTree.postOrder_length c
    rw [show (List.map (RTree.size ∘ LTree.erase) cs) = cs.map (fun c => c.erase.size) from rfl, ← ih]
    omega

def LTree.ValidParents (p : Fin 10 → Fin 10) : LTree → Prop
  | .node v cs => (∀ c ∈ cs, p c.root = v) ∧ (∀ c ∈ cs, c.ValidParents p)

mutual
  lemma parentsOf_length : ∀ (t : RTree) (s par : Nat), (t.parentsOf s par).length = t.size
    | .node cs, s, par => by
      simp only [RTree.parentsOf, RTree.size, List.length_append, List.length_singleton,
        parentsOf_length_forest cs s (s + cs.size)]
      omega
  lemma parentsOf_length_forest : ∀ (f : RForest) (s par : Nat), (f.parentsOf s par).length = f.size
    | .nil, _, _ => rfl
    | .cons c cs, s, par => by
      simp only [RForest.parentsOf, RForest.size, List.length_append,
        parentsOf_length c s par, parentsOf_length_forest cs (s + c.size) par]
end

lemma parentsOf_spec (p : Fin 10 → Fin 10) (lt : LTree) (hval : lt.ValidParents p) :
    ∀ (s par : Nat),
      (lt.erase.parentsOf s par).length = lt.postOrder.length ∧
      lt.postOrder[lt.postOrder.length - 1]'(by rw [LTree.postOrder_length]; have := lt.erase.size_pos; omega) = lt.root ∧
      (lt.erase.parentsOf s par)[lt.postOrder.length - 1]'(by rw [parentsOf_length, ← LTree.postOrder_length]; rw [LTree.postOrder_length]; have := lt.erase.size_pos; omega) = par ∧
      ∀ i (hi : i + 1 < lt.postOrder.length),
        s ≤ (lt.erase.parentsOf s par)[i]'(by rw [parentsOf_length, ← LTree.postOrder_length]; omega) ∧
        (lt.erase.parentsOf s par)[i]'(by rw [parentsOf_length, ← LTree.postOrder_length]; omega) < s + lt.postOrder.length ∧
        ∀ (hidx : (lt.erase.parentsOf s par)[i]'(by rw [parentsOf_length, ← LTree.postOrder_length]; omega) - s < lt.postOrder.length),
          lt.postOrder[(lt.erase.parentsOf s par)[i]'(by rw [parentsOf_length, ← LTree.postOrder_length]; omega) - s]'hidx = p (lt.postOrder[i]'(by omega)) := by
  match lt with
  | .node v cs =>
    simp only [LTree.ValidParents] at hval
    obtain ⟨hch, hsub⟩ := hval
    intro s par
    have hlen_eq : ((LTree.node v cs).erase.parentsOf s par).length = (LTree.node v cs).postOrder.length := by
      rw [parentsOf_length, LTree.postOrder_length]
    have hlast_xs : (LTree.node v cs).postOrder[(LTree.node v cs).postOrder.length - 1]'(by
        have := (LTree.node v cs).postOrder_length; have := (LTree.node v cs).erase.size_pos; omega) = v := by
      simp [LTree.postOrder]
    have hlast_ps : ((LTree.node v cs).erase.parentsOf s par)[(LTree.node v cs).postOrder.length - 1]'(by
        rw [hlen_eq]; have := (LTree.node v cs).postOrder_length; have := (LTree.node v cs).erase.size_pos; omega) = par := by
      have hsz : (RForest.ofList (cs.map LTree.erase)).size = (cs.flatMap LTree.postOrder).length := by
        rw [RForest.size_ofList, List.map_map, List.length_flatMap]
        congr 1; refine List.map_congr_left fun c _ => (LTree.postOrder_length c).symm
      have hpl : ((RForest.ofList (cs.map LTree.erase)).parentsOf s (s + (RForest.ofList (cs.map LTree.erase)).size)).length =
          (cs.flatMap LTree.postOrder).length := by
        have := parentsOf_length (LTree.node v cs).erase s par
        simp [LTree.erase, RTree.parentsOf, RTree.size] at this
        omega
      simp only [LTree.erase, RTree.parentsOf, LTree.postOrder, List.length_append, List.length_singleton]
      rw [List.getElem_append_right (by omega)]
      simp [hpl]
    refine ⟨hlen_eq, hlast_xs, hlast_ps, ?_⟩
    -- Prove for any prefix list of children by induction on cs
    have hlist_spec : ∀ (ds : List LTree), (∀ c ∈ ds, c ∈ cs) → (∀ c ∈ ds, p c.root = v) → (∀ c ∈ ds, c.ValidParents p) →
        ∀ (s0 myId : Nat),
          ((RForest.ofList (ds.map LTree.erase)).parentsOf s0 myId).length = (ds.flatMap LTree.postOrder).length ∧
          ∀ i (hi : i < (ds.flatMap LTree.postOrder).length),
            let pv := ((RForest.ofList (ds.map LTree.erase)).parentsOf s0 myId).getD i 0
            (pv = myId ∧ p ((ds.flatMap LTree.postOrder)[i]'hi) = v) ∨
            (s0 ≤ pv ∧ pv < s0 + (ds.flatMap LTree.postOrder).length ∧
             (ds.flatMap LTree.postOrder).getD (pv - s0) v = p ((ds.flatMap LTree.postOrder)[i]'hi)) := by
      intro ds
      induction ds with
      | nil =>
        intro _ _ _ s0 myId
        refine ⟨rfl, fun i hi => by simp at hi⟩
      | cons c ds' ih =>
        intro hmem' hch' hsub' s0 myId
        have hc_lt_sz : c.erase.size < (LTree.node v cs).erase.size := by
          have hmem_c : c ∈ cs := hmem' c List.mem_cons_self
          simp only [LTree.erase, RTree.size, RForest.size_ofList]
          have hle : c.erase.size ≤ ((cs.map LTree.erase).map RTree.size).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨c.erase, List.mem_map.mpr ⟨c, hmem_c, rfl⟩, rfl⟩)
          omega
        have hc_spec := parentsOf_spec p c (hsub' c List.mem_cons_self) s0 myId
        have hds_spec := ih (fun d hd => hmem' d (List.mem_cons_of_mem c hd)) (fun d hd => hch' d (List.mem_cons_of_mem c hd))
          (fun d hd => hsub' d (List.mem_cons_of_mem c hd)) (s0 + c.erase.size) myId
        have hc_len : (c.erase.parentsOf s0 myId).length = c.postOrder.length := hc_spec.1
        have hds_len : ((RForest.ofList (ds'.map LTree.erase)).parentsOf (s0 + c.erase.size) myId).length =
            (ds'.flatMap LTree.postOrder).length := hds_spec.1
        have htot_len : ((RForest.ofList ((c :: ds').map LTree.erase)).parentsOf s0 myId).length =
            ((c :: ds').flatMap LTree.postOrder).length := by
          simp only [List.map_cons, RForest.ofList, RForest.parentsOf, List.flatMap_cons, List.length_append]
          omega
        refine ⟨htot_len, fun i hi => ?_⟩
        simp only [List.map_cons, RForest.ofList, RForest.parentsOf, List.flatMap_cons] at hi ⊢
        by_cases hlt : i < c.postOrder.length
        · have hp_eq : (c.erase.parentsOf s0 myId ++ (RForest.ofList (ds'.map LTree.erase)).parentsOf (s0 + c.erase.size) myId).getD i 0 =
              (c.erase.parentsOf s0 myId)[i]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]; rfl
          rw [hp_eq, List.getElem_append_left hlt]
          by_cases hlast : i + 1 < c.postOrder.length
          · right
            obtain ⟨hge, hlt2, heq⟩ := hc_spec.2.2.2 i hlast
            refine ⟨hge, by simp [List.length_append]; omega, ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
            exact heq (by omega)
          · left
            have hi_eq : i = c.postOrder.length - 1 := by omega
            subst hi_eq
            refine ⟨hc_spec.2.2.1, ?_⟩
            rw [hc_spec.2.1]
            exact hch' c List.mem_cons_self
        · have hi' : i - c.postOrder.length < (ds'.flatMap LTree.postOrder).length := by
            simp only [List.flatMap_cons, List.length_append] at hi; omega
          have hp_eq : (c.erase.parentsOf s0 myId ++ (RForest.ofList (ds'.map LTree.erase)).parentsOf (s0 + c.erase.size) myId).getD i 0 =
              ((RForest.ofList (ds'.map LTree.erase)).parentsOf (s0 + c.erase.size) myId).getD (i - c.postOrder.length) 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hc_len, ← List.getD_eq_getElem?_getD]
          rw [hp_eq, List.getElem_append_right (by omega)]
          rcases hds_spec.2 (i - c.postOrder.length) hi' with ⟨hp_my, hv_eq⟩ | ⟨hge, hlt2, heq⟩
          · left; exact ⟨hp_my, hv_eq⟩
          · right
            have hcsz : c.erase.size = c.postOrder.length := c.postOrder_length.symm
            have hge' : c.postOrder.length ≤ ((RForest.ofList (ds'.map LTree.erase)).parentsOf (s0 + c.erase.size) myId).getD (i - c.postOrder.length) 0 - s0 := by omega
            refine ⟨by omega, by simp only [List.flatMap_cons, List.length_append]; omega, ?_⟩
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge', ← List.getD_eq_getElem?_getD]
            have hsub_idx : ((RForest.ofList (ds'.map LTree.erase)).parentsOf (s0 + c.erase.size) myId).getD (i - c.postOrder.length) 0 - s0 - c.postOrder.length =
                ((RForest.ofList (ds'.map LTree.erase)).parentsOf (s0 + c.erase.size) myId).getD (i - c.postOrder.length) 0 - (s0 + c.erase.size) := by omega
            rw [hsub_idx]
            exact heq
    have hsz : (RForest.ofList (cs.map LTree.erase)).size = (cs.flatMap LTree.postOrder).length := by
      rw [RForest.size_ofList, List.map_map, List.length_flatMap]
      congr 1; refine List.map_congr_left fun c _ => (LTree.postOrder_length c).symm
    obtain ⟨hpl, hspec⟩ := hlist_spec cs (fun _ h => h) hch hsub s (s + (RForest.ofList (cs.map LTree.erase)).size)
    intro i hi
    simp only [LTree.postOrder, List.length_append, List.length_singleton] at hi
    have hi_lt : i < (cs.flatMap LTree.postOrder).length := by omega
    have hps_i : ((LTree.node v cs).erase.parentsOf s par)[i]'(by rw [parentsOf_length, ← LTree.postOrder_length]; simp only [LTree.postOrder, List.length_append, List.length_singleton]; omega) =
        ((RForest.ofList (cs.map LTree.erase)).parentsOf s (s + (RForest.ofList (cs.map LTree.erase)).size)).getD i 0 := by
      simp only [LTree.erase, RTree.parentsOf]
      have hi_pl : i < ((RForest.ofList (cs.map LTree.erase)).parentsOf s (s + (RForest.ofList (cs.map LTree.erase)).size)).length := by omega
      rw [List.getElem_append_left hi_pl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_pl, Option.getD_some]
    rcases hspec i hi_lt with ⟨hp_eq, hv_eq⟩ | ⟨hge, hlt2, heq⟩
    · refine ⟨by rw [hps_i, hp_eq]; omega, by rw [hps_i, hp_eq]; simp only [LTree.postOrder, List.length_append, List.length_singleton]; omega, fun hidx => ?_⟩
      simp only [hps_i, hp_eq, LTree.postOrder]
      have hsub : s + (RForest.ofList (cs.map LTree.erase)).size - s = (cs.flatMap LTree.postOrder).length := by omega
      simp only [hsub]
      rw [List.getElem_append_right (le_refl _), List.getElem_append_left hi_lt]
      simp [hv_eq]
    · refine ⟨by rw [hps_i]; exact hge, by rw [hps_i]; simp only [LTree.postOrder, List.length_append, List.length_singleton]; omega, fun hidx => ?_⟩
      simp only [hps_i, LTree.postOrder]
      have hlt_sub : ((RForest.ofList (cs.map LTree.erase)).parentsOf s (s + (RForest.ofList (cs.map LTree.erase)).size)).getD i 0 - s < (cs.flatMap LTree.postOrder).length := by omega
      rw [List.getElem_append_left hlt_sub, List.getElem_append_left hi_lt]
      have hget : (cs.flatMap LTree.postOrder).getD (((RForest.ofList (cs.map LTree.erase)).parentsOf s (s + (RForest.ofList (cs.map LTree.erase)).size)).getD i 0 - s) v =
          (cs.flatMap LTree.postOrder)[((RForest.ofList (cs.map LTree.erase)).parentsOf s (s + (RForest.ofList (cs.map LTree.erase)).size)).getD i 0 - s]'hlt_sub := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_sub, Option.getD_some]
      rw [← hget]; exact heq
termination_by lt.erase.size

section BuildFromGraph

variable (r : Fin 10) (p : Fin 10 → Fin 10) (Φ : Fin 10 → ℝ)

private noncomputable def rankOf (v : Fin 10) : Nat :=
  (Finset.univ.filter (fun u : Fin 10 => Φ u < Φ v)).card

private lemma rankOf_lt {u v : Fin 10} (h : Φ u < Φ v) : rankOf Φ u < rankOf Φ v := by
  unfold rankOf
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact lt_trans hx h
  · intro heq
    have hu : u ∈ Finset.univ.filter (fun x : Fin 10 => Φ x < Φ v) := by simp [h]
    rw [← heq] at hu
    simp at hu

private lemma reaches_root (hpr : p r = r) (hΦ : ∀ k : Fin 10, k ≠ r → Φ k < Φ (p k)) :
    ∀ u : Fin 10, ∃ m : Nat, p^[m] u = r := by
  intro u
  have hstrong : ∀ n : Nat, ∀ x : Fin 10, (10 - rankOf Φ x) ≤ n → ∃ m : Nat, p^[m] x = r := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hcard : rankOf Φ x < 10 := by
        have : rankOf Φ x < (Finset.univ : Finset (Fin 10)).card := by
          unfold rankOf
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
          intro heq
          have hx' : x ∈ Finset.univ.filter (fun u : Fin 10 => Φ u < Φ x) := by rw [heq]; exact Finset.mem_univ x
          simp at hx'
        simpa using this
      omega
    | succ n ih =>
      intro x hx
      by_cases hxr : x = r
      · exact ⟨0, hxr⟩
      · have hlt := rankOf_lt Φ (hΦ x hxr)
        obtain ⟨m, hm⟩ := ih (p x) (by omega)
        exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
  exact hstrong 10 u (by omega)

private noncomputable def buildLTree (hpr : p r = r) (hΦ : ∀ k : Fin 10, k ≠ r → Φ k < Φ (p k))
    (v : Fin 10) : LTree :=
  let chVerts := (Finset.univ.filter (fun u : Fin 10 => u ≠ v ∧ p u = v)).toList
  let chTrees := chVerts.attach.map (fun ⟨u, hu⟩ =>
    have hrank : rankOf Φ u < rankOf Φ v := by
      have hu' : u ≠ v ∧ p u = v := by
        have := Finset.mem_toList.mp hu
        simpa using this
      have hur : u ≠ r := by
        intro h; subst h; rw [hpr] at hu'; exact hu'.1 hu'.2
      have hlt : Φ u < Φ v := by rw [← hu'.2]; exact hΦ u hur
      exact rankOf_lt Φ hlt
    buildLTree hpr hΦ u)
  .node v (chTrees.mergeSort (fun a b => keyLe (treeKey a.erase) (treeKey b.erase)))
termination_by rankOf Φ v

private lemma buildLTree_root (hpr : p r = r) (hΦ : ∀ k : Fin 10, k ≠ r → Φ k < Φ (p k)) (v : Fin 10) :
    (buildLTree r p Φ hpr hΦ v).root = v := by
  rw [buildLTree]; rfl

private lemma buildLTree_valid (hpr : p r = r) (hΦ : ∀ k : Fin 10, k ≠ r → Φ k < Φ (p k)) (v : Fin 10) :
    (buildLTree r p Φ hpr hΦ v).ValidParents p := by
  rw [buildLTree]
  simp only [LTree.ValidParents]
  constructor
  · intro c hc
    have hc' := (List.mem_mergeSort (le := fun (a b : LTree) => keyLe (treeKey a.erase) (treeKey b.erase))).mp hc
    rw [List.mem_map] at hc'
    obtain ⟨⟨u, hu⟩, _, rfl⟩ := hc'
    rw [buildLTree_root]
    have := Finset.mem_toList.mp hu
    exact (Finset.mem_filter.mp this).2.2
  · intro c hc
    have hc' := (List.mem_mergeSort (le := fun (a b : LTree) => keyLe (treeKey a.erase) (treeKey b.erase))).mp hc
    rw [List.mem_map] at hc'
    obtain ⟨⟨u, hu⟩, _, rfl⟩ := hc'
    have hu' : u ≠ v ∧ p u = v := (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).2
    have hur : u ≠ r := by intro h; subst h; rw [hpr] at hu'; exact hu'.1 hu'.2
    have hrank : rankOf Φ u < rankOf Φ v := rankOf_lt Φ (by rw [← hu'.2]; exact hΦ u hur)
    exact buildLTree_valid hpr hΦ u
termination_by rankOf Φ v

private lemma buildLTree_mem_iff (hpr : p r = r) (hΦ : ∀ k : Fin 10, k ≠ r → Φ k < Φ (p k))
    (v : Fin 10) : ∀ (x : Fin 10), x ∈ (buildLTree r p Φ hpr hΦ v).postOrder ↔ ∃ m : Nat, p^[m] x = v := by
  have ih : ∀ u : Fin 10, rankOf Φ u < rankOf Φ v → ∀ x : Fin 10,
      x ∈ (buildLTree r p Φ hpr hΦ u).postOrder ↔ ∃ m : Nat, p^[m] x = u := by
    intro u hrank x
    exact buildLTree_mem_iff hpr hΦ u x
  intro x
  rw [buildLTree]
  simp only [LTree.postOrder, List.mem_append, List.mem_singleton, List.mem_flatMap]
  constructor
  · rintro (⟨c, hc, hxc⟩ | rfl)
    · have hc' := (List.mem_mergeSort (le := fun (a b : LTree) => keyLe (treeKey a.erase) (treeKey b.erase))).mp hc
      rw [List.mem_map] at hc'
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := hc'
      have hu' : u ≠ v ∧ p u = v := (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).2
      have hur : u ≠ r := by intro h; subst h; rw [hpr] at hu'; exact hu'.1 hu'.2
      have hrank : rankOf Φ u < rankOf Φ v := rankOf_lt Φ (by rw [← hu'.2]; exact hΦ u hur)
      obtain ⟨m, hm⟩ := (ih u hrank x).mp hxc
      exact ⟨m + 1, by rw [Function.iterate_succ_apply', hm, hu'.2]⟩
    · exact ⟨0, rfl⟩
  · rintro ⟨m, hm⟩
    induction m generalizing x with
    | zero => right; exact hm
    | succ m ih_m =>
      by_cases hxv : x = v
      · right; exact hxv
      · -- Consider y = p^[m] x; if y = v, use ih_m; else y is a child of v!
        by_cases hyv : p^[m] x = v
        · exact ih_m x hyv
        · left
          set y := p^[m] x
          have hpy : p y = v := by rw [← Function.iterate_succ_apply' p m x]; exact hm
          have hy_mem : y ∈ (Finset.univ.filter (fun u : Fin 10 => u ≠ v ∧ p u = v)).toList := by
            rw [Finset.mem_toList]; simp [hyv, hpy]
          have hyr : y ≠ r := by intro h; subst h; rw [hpr] at hpy; exact hyv hpy
          have hrank : rankOf Φ y < rankOf Φ v := rankOf_lt Φ (by rw [← hpy]; exact hΦ y hyr)
          refine ⟨buildLTree r p Φ hpr hΦ y, ?_, (ih y hrank x).mpr ⟨m, rfl⟩⟩
          rw [List.mem_mergeSort]
          rw [List.mem_map]
          exact ⟨⟨y, hy_mem⟩, List.mem_attach _ _, rfl⟩
termination_by rankOf Φ v

private lemma phi_le_of_mem (hpr : p r = r) (hΦ : ∀ k : Fin 10, k ≠ r → Φ k < Φ (p k))
    {v x : Fin 10} (hx : x ∈ (buildLTree r p Φ hpr hΦ v).postOrder) :
    Φ x ≤ Φ v ∧ (x ≠ v → Φ x < Φ v) := by
  obtain ⟨m, hm⟩ := (buildLTree_mem_iff r p Φ hpr hΦ v x).mp hx
  clear hx
  induction m generalizing x with
  | zero =>
    simp at hm
    exact ⟨by rw [hm], fun h => (h hm).elim⟩
  | succ m ih =>
    by_cases hxr : x = r
    · have hiter : ∀ k, p^[k] r = r := fun k => by
        induction k with
        | zero => rfl
        | succ k ik => rw [Function.iterate_succ_apply' p k r, ik, hpr]
      rw [hxr, hiter] at hm
      exact ⟨by rw [hxr, hm], fun h => (h (hxr.trans hm)).elim⟩
    · have hlt : Φ x < Φ (p x) := hΦ x hxr
      have hpx : p^[m] (p x) = v := by rw [← Function.iterate_succ_apply p m x]; exact hm
      have ⟨hle, _⟩ := ih hpx
      exact ⟨le_of_lt (lt_of_lt_of_le hlt hle), fun _ => lt_of_lt_of_le hlt hle⟩

private lemma buildLTree_nodup (hpr : p r = r) (hΦ : ∀ k : Fin 10, k ≠ r → Φ k < Φ (p k))
    (v : Fin 10) : (buildLTree r p Φ hpr hΦ v).postOrder.Nodup := by
  rw [buildLTree]
  simp only [LTree.postOrder]
  rw [List.nodup_append]
  refine ⟨?_, List.nodup_singleton v, ?_⟩
  · -- Flatmap of disjoint nodup lists
    rw [List.nodup_flatMap]
    constructor
    · intro c hc
      have hc' := (List.mem_mergeSort (le := fun (a b : LTree) => keyLe (treeKey a.erase) (treeKey b.erase))).mp hc
      rw [List.mem_map] at hc'
      obtain ⟨⟨u, hu⟩, _, rfl⟩ := hc'
      have hu' : u ≠ v ∧ p u = v := (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).2
      have hur : u ≠ r := by intro h; subst h; rw [hpr] at hu'; exact hu'.1 hu'.2
      have hrank : rankOf Φ u < rankOf Φ v := rankOf_lt Φ (by rw [← hu'.2]; exact hΦ u hur)
      exact buildLTree_nodup hpr hΦ u
    · -- Pairwise disjointness of children's postOrders
      have hnd_verts : ((Finset.univ.filter (fun u : Fin 10 => u ≠ v ∧ p u = v)).toList).Nodup :=
        Finset.nodup_toList _
      have hpw_raw : ((Finset.univ.filter (fun u : Fin 10 => u ≠ v ∧ p u = v)).toList.attach.map
          (fun ⟨u, hu⟩ => buildLTree r p Φ hpr hΦ u)).Pairwise (fun a b => a.root ≠ b.root) := by
        rw [List.pairwise_map]
        have hpw_att : ((Finset.univ.filter (fun u : Fin 10 => u ≠ v ∧ p u = v)).toList.attach).Pairwise
            (fun a b => a.1 ≠ b.1) := by
          have hnd_att := List.nodup_attach.mpr hnd_verts
          exact hnd_att.imp (fun h heq => h (Subtype.ext heq))
        refine hpw_att.imp fun {a b} hab => ?_
        simpa [buildLTree_root] using hab
      have hperm := List.mergeSort_perm
        ((Finset.univ.filter (fun u : Fin 10 => u ≠ v ∧ p u = v)).toList.attach.map
          (fun ⟨u, hu⟩ => buildLTree r p Φ hpr hΦ u))
        (fun a b => keyLe (treeKey a.erase) (treeKey b.erase))
      have hpw_sorted : (((Finset.univ.filter (fun u : Fin 10 => u ≠ v ∧ p u = v)).toList.attach.map
          (fun ⟨u, hu⟩ => buildLTree r p Φ hpr hΦ u)).mergeSort
          (fun a b => keyLe (treeKey a.erase) (treeKey b.erase))).Pairwise (fun a b => a.root ≠ b.root) :=
        (List.Perm.pairwise_iff (fun {a b} h => Ne.symm h) hperm).mpr hpw_raw
      -- Every pair of distinct children c1, c2 has disjoint postOrder!
      refine hpw_sorted.imp_of_mem fun {a b} ha hb hab => ?_
      intro x hxa hxb
      have ha' := (List.mem_mergeSort (le := fun (a b : LTree) => keyLe (treeKey a.erase) (treeKey b.erase))).mp ha
      have hb' := (List.mem_mergeSort (le := fun (a b : LTree) => keyLe (treeKey a.erase) (treeKey b.erase))).mp hb
      rw [List.mem_map] at ha' hb'
      obtain ⟨⟨ua, hua⟩, _, rfl⟩ := ha'
      obtain ⟨⟨ub, hub⟩, _, rfl⟩ := hb'
      simp only [buildLTree_root] at hab
      have hua' : ua ≠ v ∧ p ua = v := (Finset.mem_filter.mp (Finset.mem_toList.mp hua)).2
      have hub' : ub ≠ v ∧ p ub = v := (Finset.mem_filter.mp (Finset.mem_toList.mp hub)).2
      obtain ⟨ma, hma⟩ := (buildLTree_mem_iff r p Φ hpr hΦ ua x).mp hxa
      obtain ⟨mb, hmb⟩ := (buildLTree_mem_iff r p Φ hpr hΦ ub x).mp hxb
      -- Compare ma and mb: if ma = mb then ua = ub; if ma < mb then v is on path from ua to ub, contradicting Φ!
      have hnotlt : ∀ {u1 u2 : Fin 10} {m1 m2 : Nat}, u1 ≠ v → p u1 = v → u2 ≠ v → p u2 = v →
          p^[m1] x = u1 → p^[m2] x = u2 → m1 < m2 → False := by
        intro u1 u2 m1 m2 hu1v hpu1 hu2v hpu2 hm1 hm2 hlt
        have hstep : p^[m2 - m1 - 1] v = u2 := by
          have h1 : m2 = (m2 - m1 - 1) + 1 + m1 := by omega
          rw [h1, Function.iterate_add_apply, hm1, Function.iterate_succ_apply, hpu1] at hm2
          exact hm2
        have hv_in : v ∈ (buildLTree r p Φ hpr hΦ u2).postOrder :=
          (buildLTree_mem_iff r p Φ hpr hΦ u2 v).mpr ⟨m2 - m1 - 1, hstep⟩
        have hle := (phi_le_of_mem r p Φ hpr hΦ hv_in).1
        have hu2r : u2 ≠ r := by intro h; subst h; rw [hpr] at hpu2; exact hu2v hpu2
        have hlt2 : Φ u2 < Φ v := by rw [← hpu2]; exact hΦ u2 hu2r
        linarith
      rcases lt_trichotomy ma mb with hlt | rfl | hgt
      · exact hnotlt hua'.1 hua'.2 hub'.1 hub'.2 hma hmb hlt
      · exact hab (hma.symm.trans hmb)
      · exact hnotlt hub'.1 hub'.2 hua'.1 hua'.2 hmb hma hgt
  · intro x hx y hy
    simp only [List.mem_singleton] at hy
    rw [List.mem_flatMap] at hx
    obtain ⟨c, hc, hxc⟩ := hx
    have hc' := (List.mem_mergeSort (le := fun (a b : LTree) => keyLe (treeKey a.erase) (treeKey b.erase))).mp hc
    rw [List.mem_map] at hc'
    obtain ⟨⟨u, hu⟩, _, rfl⟩ := hc'
    have hu' : u ≠ v ∧ p u = v := (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).2
    have hur : u ≠ r := by intro h; subst h; rw [hpr] at hu'; exact hu'.1 hu'.2
    have hlt_uv : Φ u < Φ v := by rw [← hu'.2]; exact hΦ u hur
    have hle_xu := (phi_le_of_mem r p Φ hpr hΦ hxc).1
    intro hxy; rw [hxy, hy] at hle_xu; linarith
termination_by rankOf Φ v

private lemma buildLTree_mem_canon (hpr : p r = r) (hΦ : ∀ k : Fin 10, k ≠ r → Φ k < Φ (p k))
    (v : Fin 10) : (buildLTree r p Φ hpr hΦ v).erase ∈ allCanonTrees (buildLTree r p Φ hpr hΦ v).erase.size := by
  rw [buildLTree]
  simp only [LTree.erase]
  set sorted := ((Finset.univ.filter (fun u : Fin 10 => u ≠ v ∧ p u = v)).toList.attach.map
      (fun ⟨u, hu⟩ => buildLTree r p Φ hpr hΦ u)).mergeSort
      (fun a b => keyLe (treeKey a.erase) (treeKey b.erase))
  refine mem_allCanonTrees_of_sorted (1 + (RForest.ofList (sorted.map LTree.erase)).size) (by omega)
    (sorted.map LTree.erase) (by rw [RForest.size_ofList]; omega) ?_ ?_
  · intro t ht
    rw [List.mem_map] at ht
    obtain ⟨c, hc, rfl⟩ := ht
    have hc' := (List.mem_mergeSort (le := fun (a b : LTree) => keyLe (treeKey a.erase) (treeKey b.erase))).mp hc
    rw [List.mem_map] at hc'
    obtain ⟨⟨u, hu⟩, _, rfl⟩ := hc'
    have hu' : u ≠ v ∧ p u = v := (Finset.mem_filter.mp (Finset.mem_toList.mp hu)).2
    have hur : u ≠ r := by intro h; subst h; rw [hpr] at hu'; exact hu'.1 hu'.2
    have hrank : rankOf Φ u < rankOf Φ v := rankOf_lt Φ (by rw [← hu'.2]; exact hΦ u hur)
    exact buildLTree_mem_canon hpr hΦ u
  · rw [List.pairwise_map]
    exact List.pairwise_mergeSort (le := fun (a b : LTree) => keyLe (treeKey a.erase) (treeKey b.erase))
      (fun _ _ _ h1 h2 => keyLe_trans h1 h2) (fun a b => by simpa [Bool.or_eq_true] using keyLe_total (treeKey a.erase) (treeKey b.erase)) _
termination_by rankOf Φ v

/-- Main tree isomorphism theorem: any acyclic parent map on `Fin 10` rooted at `r`
    is isomorphic to some canonical tree `t ∈ allCanonTrees 10`. -/
theorem exists_canon_tree_iso (hpr : p r = r) (hΦ : ∀ k : Fin 10, k ≠ r → Φ k < Φ (p k)) :
    ∃ (t : RTree) (ht : t ∈ allCanonTrees 10) (htp : ∀ k < 9, t.toParents.getD k 9 < 10)
      (e : Fin 10 ≃ Fin 10),
      ∀ k : Fin 9, p (e k.castSucc) = e ⟨t.toParents.getD k.val 9, htp k.val k.isLt⟩ := by
  let lt := buildLTree r p Φ hpr hΦ r
  let xs := lt.postOrder
  have hnd : xs.Nodup := buildLTree_nodup r p Φ hpr hΦ r
  have hall : ∀ x : Fin 10, x ∈ xs := fun x =>
    (buildLTree_mem_iff r p Φ hpr hΦ r x).mpr (reaches_root r p Φ hpr hΦ x)
  have hlen : xs.length = 10 := by
    have h1 : xs.toFinset = Finset.univ := by ext x; simp [hall x]
    have h2 := List.toFinset_card_of_nodup hnd
    rw [h1, Finset.card_univ, Fintype.card_fin] at h2
    exact h2.symm
  have hsz : lt.erase.size = 10 := by rw [← LTree.postOrder_length, hlen]
  have ht : lt.erase ∈ allCanonTrees 10 := by
    rw [← hsz]; exact buildLTree_mem_canon r p Φ hpr hΦ r
  have hval : lt.ValidParents p := buildLTree_valid r p Φ hpr hΦ r
  have hspec := parentsOf_spec p lt hval 0 9
  have hps_len : (lt.erase.parentsOf 0 9).length = 10 := by rw [hspec.1, hlen]
  have htp_get : ∀ k (hk : k < 9), lt.erase.toParents.getD k 9 = (lt.erase.parentsOf 0 9)[k]'(by rw [hps_len]; omega) := by
    intro k hk
    unfold RTree.toParents
    have hsz9 : lt.erase.size - 1 = 9 := by omega
    rw [hsz9]
    have hdl : ((lt.erase.parentsOf 0 9).dropLast).length = 9 := by simp [hps_len]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp [List.getElem_dropLast]
  have htp : ∀ k < 9, lt.erase.toParents.getD k 9 < 10 := by
    intro k hk
    rw [htp_get k hk]
    have hlt10 := (hspec.2.2.2 k (by omega)).2.1
    have hlen' : lt.postOrder.length = 10 := hlen
    omega
  let f : Fin 10 → Fin 10 := fun i => xs[i.val]'(by omega)
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, rfl⟩
    intro i j hij
    have := (List.Nodup.getElem_inj_iff hnd).mp hij
    exact Fin.ext this
  let e : Fin 10 ≃ Fin 10 := Equiv.ofBijective f hbij
  refine ⟨lt.erase, ht, htp, e, ?_⟩
  intro k
  have hspec_k := hspec.2.2.2 k.val (by omega)
  have heq : p (xs[k.val]'(by omega)) = xs[(lt.erase.parentsOf 0 9)[k.val]'(by omega)]'(by omega) := by
    have := hspec_k.2.2 (by omega)
    simpa using this.symm
  change p (f k.castSucc) = f ⟨lt.erase.toParents.getD k.val 9, htp k.val k.isLt⟩
  simp only [f, Fin.val_castSucc, htp_get k.val k.isLt]
  exact heq

end BuildFromGraph
end Monostable9

-- ===== from Monostable9/Main.lean =====
/-!
# Disproof of the Existence of a Monostable Homogeneous 9-Simplex

This file proves that **no monostable homogeneous 9-simplex exists in ℝ⁹** — in fact,
every nondegenerate 9-simplex in ℝ⁹ has **at least two stable facets**.

This settles the lone remaining open dimension (d = 9) of Dawson's 1985 problem on
monostable homogeneous simplices (monostable-homogeneous-simplex-dimension-nine on
Left to Solve).
-/

namespace Monostable9


/-- The centroid (center of mass of a homogeneous simplex) of 10 vertices in ℝ⁹. -/
noncomputable def centroid (v : Fin 10 → EuclideanSpace ℝ (Fin 9)) : EuclideanSpace ℝ (Fin 9) :=
  (1 / 10 : ℝ) • ∑ i : Fin 10, v i

/-- Facet k of a 9-simplex v is **stable** if the orthogonal projection p of the
centroid onto the affine hull of the remaining 9 vertices lies in the relative interior
of facet k (i.e., p is a strictly positive convex combination of {v j | j ≠ k}). -/
def IsStableFacet (v : Fin 10 → EuclideanSpace ℝ (Fin 9)) (k : Fin 10) : Prop :=
  ∃ (p : EuclideanSpace ℝ (Fin 9)) (c : Fin 10 → ℝ),
    c k = 0 ∧
    (∀ j : Fin 10, j ≠ k → 0 < c j) ∧
    (∑ j : Fin 10, c j = 1) ∧
    p = ∑ j : Fin 10, c j • v j ∧
    (∀ i j : Fin 10, i ≠ k → j ≠ k → inner ℝ (p - centroid v) (v i - v j) = 0)

/-- A 9-simplex v is **monostable** if its vertices are affinely independent and it has
exactly one stable facet. -/
def IsMonostable (v : Fin 10 → EuclideanSpace ℝ (Fin 9)) : Prop :=
  AffineIndependent ℝ v ∧ ∃! k : Fin 10, IsStableFacet v k

private lemma sum_centered (v : Fin 10 → EuclideanSpace ℝ (Fin 9)) :
    ∑ i : Fin 10, (v i - centroid v) = 0 := by
  simp only [centroid, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

/-- Coordinate-sum formula for inner ℝ on EuclideanSpace ℝ (Fin 9). -/
private lemma inner_eq_sum (x y : EuclideanSpace ℝ (Fin 9)) :
    inner ℝ x y = ∑ j : Fin 9, x j * y j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_comm]

/-- Helper: build an EuclideanSpace ℝ (Fin 9) from Fin 9 → ℝ. -/
private noncomputable def toEuc (f : Fin 9 → ℝ) : EuclideanSpace ℝ (Fin 9) :=
  (EuclideanSpace.equiv (Fin 9) ℝ).symm f

private lemma toEuc_apply (f : Fin 9 → ℝ) (j : Fin 9) : toEuc f j = f j := rfl

/-- Given an affinely independent 9-simplex v, the 9×9 edge matrix
A i j = (v i.castSucc - v (Fin.last 9)) j is nonsingular (IsUnit A.det). -/
private lemma edgeMatrix_det_isUnit
    (v : Fin 10 → EuclideanSpace ℝ (Fin 9)) (hv : AffineIndependent ℝ v) :
    IsUnit (Matrix.of fun (i j : Fin 9) => (v i.castSucc - v (Fin.last 9)) j).det := by
  set A : Matrix (Fin 9) (Fin 9) ℝ :=
    Matrix.of fun i j => (v i.castSucc - v (Fin.last 9)) j
  have hli : LinearIndependent ℝ (fun i : Fin 9 => v i.castSucc - v (Fin.last 9)) := by
    have h1 := (affineIndependent_iff_linearIndependent_vsub ℝ v (Fin.last 9)).mp hv
    have h2 : (fun i : Fin 9 => v i.castSucc - v (Fin.last 9)) =
        (fun x : {x : Fin 10 // x ≠ Fin.last 9} => v x -ᵥ v (Fin.last 9)) ∘
        (fun i : Fin 9 => ⟨i.castSucc, Fin.castSucc_ne_last i⟩) := by
      ext i j; rfl
    rw [h2]
    exact h1.comp _ fun a b hab => Fin.castSucc_injective 9 (congrArg Subtype.val hab)
  have hinjT : Function.Injective A.transpose.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hsum : ∑ i : Fin 9, c i • (v i.castSucc - v (Fin.last 9)) = 0 := by
      ext j
      have hj := congrFun hc j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, Pi.zero_apply, A] at hj
      have hcoord : (∑ i : Fin 9, c i • (v i.castSucc - v (Fin.last 9))) j =
          ∑ i : Fin 9, c i * (v i.castSucc - v (Fin.last 9)) j := by
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hcoord]
      simpa [mul_comm] using hj
    have hzero := (Fintype.linearIndependent_iff.mp hli) c hsum
    ext i; exact hzero i
  have hdetT : A.transpose.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx0, hAx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hxeq : x = 0 := hinjT (by rw [map_zero]; exact hAx)
    exact hx0 hxeq
  rw [Matrix.det_transpose] at hdetT
  exact isUnit_iff_ne_zero.mpr hdetT

/-- Construct the 10 outward dual normal vectors w : Fin 10 → EuclideanSpace ℝ (Fin 9)
of an affinely independent 9-simplex v. -/
private lemma exists_dual_normals
    (v : Fin 10 → EuclideanSpace ℝ (Fin 9)) (hv : AffineIndependent ℝ v) :
    ∃ w : Fin 10 → EuclideanSpace ℝ (Fin 9),
      (∀ k i : Fin 10, inner ℝ (w k) (v i - centroid v) = if i = k then -9 else 1) ∧
      (∑ k : Fin 10, w k = 0) ∧
      (∀ k : Fin 10, w k ≠ 0) ∧
      (∀ j k : Fin 10, j ≠ k → w j ≠ w k) ∧
      (∀ d : EuclideanSpace ℝ (Fin 9), (∀ k : Fin 10, inner ℝ (w k) d = 0) → d = 0) := by
  set A : Matrix (Fin 9) (Fin 9) ℝ :=
    Matrix.of fun i j => (v i.castSucc - v (Fin.last 9)) j
  have hunit : IsUnit A.det := edgeMatrix_det_isUnit v hv
  obtain ⟨Ainv, hAAinv, hAinvA⟩ : ∃ Ainv : Matrix (Fin 9) (Fin 9) ℝ, A * Ainv = 1 ∧ Ainv * A = 1 :=
    ⟨A⁻¹, Matrix.mul_nonsing_inv A hunit, Matrix.nonsing_inv_mul A hunit⟩
  have hsolve : ∀ b : Fin 9 → ℝ, ∀ i : Fin 9,
      inner ℝ (toEuc (Ainv.mulVec b)) (v i.castSucc - v (Fin.last 9)) = b i := by
    intro b i
    rw [inner_eq_sum]
    have hmul : (A * Ainv).mulVec b i = b i := by rw [hAAinv, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec] at hmul
    generalize hx : Ainv.mulVec b = x at hmul ⊢
    simp only [Matrix.mulVec, dotProduct] at hmul ⊢
    rw [← hmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.of_apply, toEuc_apply, A, mul_comm]
  let rhs : Fin 10 → Fin 9 → ℝ := fun k i =>
    if k = Fin.last 9 then 10 else if i.castSucc = k then -10 else 0
  let w : Fin 10 → EuclideanSpace ℝ (Fin 9) := fun k => toEuc (Ainv.mulVec (rhs k))
  have hdiff : ∀ k : Fin 10, ∀ i : Fin 10,
      inner ℝ (w k) ((v i - centroid v) - (v (Fin.last 9) - centroid v)) =
        (if i = k then -9 else 1) - (if Fin.last 9 = k then -9 else 1) := by
    intro k i
    have hsub : (v i - centroid v) - (v (Fin.last 9) - centroid v) = v i - v (Fin.last 9) := by
      abel
    rw [hsub]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp
    · rw [hsolve (rhs k) i']
      dsimp only [rhs]
      by_cases h1 : k = Fin.last 9
      · subst h1
        have hne : i'.castSucc ≠ Fin.last 9 := Fin.castSucc_ne_last i'
        simp only [hne, ↓reduceIte]; norm_num
      · have hne9 : Fin.last 9 ≠ k := Ne.symm h1
        by_cases h2 : i'.castSucc = k
        · simp only [h1, hne9, h2, ↓reduceIte]; norm_num
        · simp only [h1, hne9, h2, ↓reduceIte]; norm_num
  have hinner : ∀ k i : Fin 10, inner ℝ (w k) (v i - centroid v) = if i = k then -9 else 1 := by
    intro k i
    have hsum_lhs : ∑ j : Fin 10, inner ℝ (w k) ((v j - centroid v) - (v (Fin.last 9) - centroid v)) =
        -10 * inner ℝ (w k) (v (Fin.last 9) - centroid v) := by
      have h1 : ∀ j : Fin 10, inner ℝ (w k) ((v j - centroid v) - (v (Fin.last 9) - centroid v)) =
          inner ℝ (w k) (v j - centroid v) - inner ℝ (w k) (v (Fin.last 9) - centroid v) :=
        fun j => inner_sub_right _ _ _
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, ← inner_sum, sum_centered, inner_zero_right,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hsum_rhs : ∑ j : Fin 10, ((if j = k then (-9 : ℝ) else 1) - (if Fin.last 9 = k then -9 else 1)) =
        -10 * (if Fin.last 9 = k then (-9 : ℝ) else 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have hsum_if : ∑ j : Fin 10, (if j = k then (-9 : ℝ) else 1) = 0 := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
        have hc1 : (Finset.univ.filter (fun j : Fin 10 => j = k)).card = 1 := by
          rw [Finset.filter_eq']; simp
        have hc2 : (Finset.univ.filter (fun j : Fin 10 => ¬ j = k)).card = 9 := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 10))) (p := fun j => j = k)
          simp only [Finset.card_univ, Fintype.card_fin] at this
          omega
        rw [hc1, hc2]; norm_num
      rw [hsum_if, nsmul_eq_mul]; split_ifs <;> norm_num
    have h9 : inner ℝ (w k) (v (Fin.last 9) - centroid v) = if Fin.last 9 = k then -9 else 1 := by
      have hcomb : ∑ j : Fin 10, inner ℝ (w k) ((v j - centroid v) - (v (Fin.last 9) - centroid v)) =
          ∑ j : Fin 10, ((if j = k then (-9 : ℝ) else 1) - (if Fin.last 9 = k then -9 else 1)) :=
        Finset.sum_congr rfl fun j _ => hdiff k j
      rw [hsum_lhs, hsum_rhs] at hcomb
      linarith
    have hi := hdiff k i
    rw [inner_sub_right, h9] at hi
    linarith
  have hsum_w : ∑ k : Fin 10, w k = 0 := by
    have hA0 : A.mulVec (fun j => (∑ k : Fin 10, w k) j) = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, A]
      have hinner_sum : inner ℝ (∑ k : Fin 10, w k) (v i.castSucc - v (Fin.last 9)) = 0 := by
        have hsub : v i.castSucc - v (Fin.last 9) =
            (v i.castSucc - centroid v) - (v (Fin.last 9) - centroid v) := by abel
        rw [hsub, sum_inner]
        have hterm : ∀ k : Fin 10, inner ℝ (w k) ((v i.castSucc - centroid v) - (v (Fin.last 9) - centroid v)) =
            (if i.castSucc = k then (-9 : ℝ) else 1) - (if Fin.last 9 = k then -9 else 1) :=
          fun k => by rw [inner_sub_right, hinner k i.castSucc, hinner k (Fin.last 9)]
        simp_rw [hterm, Finset.sum_sub_distrib]
        have hsum_if : ∀ a : Fin 10, ∑ k : Fin 10, (if a = k then (-9 : ℝ) else 1) = 0 := by
          intro a
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
          have hc1 : (Finset.univ.filter (fun k : Fin 10 => a = k)).card = 1 := by
            have : Finset.univ.filter (fun k : Fin 10 => a = k) = {a} := by
              ext k; simp [eq_comm]
            rw [this]; simp
          have hc2 : (Finset.univ.filter (fun k : Fin 10 => ¬ a = k)).card = 9 := by
            have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 10))) (p := fun k => a = k)
            simp only [Finset.card_univ, Fintype.card_fin] at this
            omega
          rw [hc1, hc2]; norm_num
        rw [hsum_if i.castSucc, hsum_if (Fin.last 9), sub_self]
      rw [inner_eq_sum] at hinner_sum
      simpa [mul_comm] using hinner_sum
    have hmul0 := congrArg (Ainv.mulVec) hA0
    rw [Matrix.mulVec_mulVec, hAinvA, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul0
    ext j
    exact congrFun hmul0 j
  have hne0 : ∀ k : Fin 10, w k ≠ 0 := by
    intro k hk
    have h := hinner k k
    rw [hk, inner_zero_left] at h
    norm_num at h
  have hneq : ∀ j k : Fin 10, j ≠ k → w j ≠ w k := by
    intro j k hjk hEq
    have h1 := hinner j j
    have h2 := hinner k j
    rw [← hEq] at h2
    simp only [↓reduceIte, hjk] at h1 h2
    linarith
  have hdual_zero : ∀ d : EuclideanSpace ℝ (Fin 9), (∀ k : Fin 10, inner ℝ (w k) d = 0) → d = 0 := by
    intro d hd
    set B : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun i j => (w i.castSucc) j
    have hBA : B * A.transpose = (-10 : ℝ) • (1 : Matrix (Fin 9) (Fin 9) ℝ) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, B]
      have h1 := hsolve (rhs i.castSucc) j
      rw [inner_eq_sum] at h1
      have h2 : ∑ x : Fin 9, (w i.castSucc) x * (v j.castSucc - v (Fin.last 9)) x = rhs i.castSucc j := h1
      simp only [Matrix.of_apply, A]
      rw [h2]
      dsimp only [rhs]
      have hne : i.castSucc ≠ Fin.last 9 := Fin.castSucc_ne_last i
      simp only [hne, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hne2 : j.castSucc ≠ i.castSucc := fun h => hij (Fin.castSucc_injective 9 h).symm
        simp [hij, hne2]
    have hdetB : B.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hBA
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one,
        Fintype.card_fin] at h1
      norm_num at h1
    have hBd : B.mulVec (fun j => d j) = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, B]
      have hi := hd i.castSucc
      rw [inner_eq_sum] at hi
      exact hi
    obtain ⟨Binv, hBinvB⟩ : ∃ Binv : Matrix (Fin 9) (Fin 9) ℝ, Binv * B = 1 :=
      ⟨B⁻¹, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hdetB)⟩
    have hinv := congrArg (Binv.mulVec) hBd
    rw [Matrix.mulVec_mulVec, hBinvB,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    ext j
    exact congrFun hinv j
  exact ⟨w, hinner, hsum_w, hne0, hneq, hdual_zero⟩

/-- Stability criterion: if inner ℝ (w j) (w k) < inner ℝ (w k) (w k) for all j ≠ k,
then facet k is stable. -/
private lemma isStableFacet_of_inner_lt
    (v w : Fin 10 → EuclideanSpace ℝ (Fin 9))
    (hinner : ∀ k i : Fin 10, inner ℝ (w k) (v i - centroid v) = if i = k then -9 else 1)
    (hsum_w : ∑ k : Fin 10, w k = 0)
    (hne0 : ∀ k : Fin 10, w k ≠ 0)
    (hdual_zero : ∀ d : EuclideanSpace ℝ (Fin 9), (∀ k : Fin 10, inner ℝ (w k) d = 0) → d = 0)
    (k : Fin 10)
    (hlt : ∀ j : Fin 10, j ≠ k → inner ℝ (w j) (w k) < inner ℝ (w k) (w k)) :
    IsStableFacet v k := by
  have hkk_pos : 0 < inner ℝ (w k) (w k) := real_inner_self_pos.mpr (hne0 k)
  let c : Fin 10 → ℝ := fun j => (1 - inner ℝ (w j) (w k) / inner ℝ (w k) (w k)) / 10
  let p : EuclideanSpace ℝ (Fin 9) := ∑ j : Fin 10, c j • v j
  have hck : c k = 0 := by
    dsimp only [c]
    rw [div_self (ne_of_gt hkk_pos), sub_self, zero_div]
  have hcpos : ∀ j : Fin 10, j ≠ k → 0 < c j := by
    intro j hjk
    dsimp only [c]
    have hdiv : inner ℝ (w j) (w k) / inner ℝ (w k) (w k) < 1 :=
      (div_lt_one hkk_pos).mpr (hlt j hjk)
    linarith
  have hcsum : ∑ j : Fin 10, c j = 1 := by
    dsimp only [c]
    have hsum_in : ∑ j : Fin 10, inner ℝ (w j) (w k) = 0 := by
      rw [← sum_inner, hsum_w, inner_zero_left]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_in]
    norm_num
  have hp_sub : p - centroid v = (1 / inner ℝ (w k) (w k)) • w k := by
    have hdiff0 : (p - centroid v) - (1 / inner ℝ (w k) (w k)) • w k = 0 := by
      apply hdual_zero
      intro m
      rw [inner_sub_right]
      have hp_eq : p - centroid v = ∑ j : Fin 10, c j • (v j - centroid v) := by
        simp only [p, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hcsum, one_smul]
      rw [hp_eq, inner_sum]
      have hterm : ∀ j : Fin 10, inner ℝ (w m) (c j • (v j - centroid v)) =
          c j * (if j = m then (-9 : ℝ) else 1) := by
        intro j
        rw [inner_smul_right, hinner m j]
      simp_rw [hterm]
      have hsplit : ∑ j : Fin 10, c j * (if j = m then (-9 : ℝ) else 1) =
          (∑ j : Fin 10, c j) - 10 * c m := by
        have : ∀ j : Fin 10, c j * (if j = m then (-9 : ℝ) else 1) =
            c j - if j = m then 10 * c j else 0 := by
          intro j; split_ifs <;> ring
        simp_rw [this]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ m)]
      rw [hsplit, hcsum]
      have hcm : 1 - 10 * c m = inner ℝ (w m) (w k) / inner ℝ (w k) (w k) := by
        dsimp only [c]; ring
      rw [hcm, inner_smul_right]
      ring
    exact sub_eq_zero.mp hdiff0
  refine ⟨p, c, hck, hcpos, hcsum, rfl, ?_⟩
  intro i j hi hj
  rw [hp_sub, real_inner_smul_left]
  have hsub : v i - v j = (v i - centroid v) - (v j - centroid v) := by abel
  rw [hsub, inner_sub_right, hinner k i, hinner k j, if_neg hi, if_neg hj, sub_self, mul_zero]

/-- Strict norm increase along an instability edge. -/
private lemma norm_sq_lt_of_inner_ge
    (x y : EuclideanSpace ℝ (Fin 9)) (hne : y ≠ x)
    (hge : inner ℝ x x ≤ inner ℝ y x) :
    inner ℝ x x < inner ℝ y y := by
  have hpos : 0 < inner ℝ (y - x) (y - x) :=
    real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
  have hexp : inner ℝ (y - x) (y - x) =
      inner ℝ y y - 2 * inner ℝ y x + inner ℝ x x := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm x y]
    ring
  linarith

/-- **Main Theorem (Strong Form)**: Every nondegenerate homogeneous 9-simplex in ℝ⁹ has
at least two distinct stable facets. -/
theorem at_least_two_stable_facets
    (v : Fin 10 → EuclideanSpace ℝ (Fin 9)) (hv : AffineIndependent ℝ v) :
    ∃ k₁ k₂ : Fin 10, k₁ ≠ k₂ ∧ IsStableFacet v k₁ ∧ IsStableFacet v k₂ := by
  classical
  by_contra h
  push_neg at h
  have hexists_r : ∃ r : Fin 10, ∀ k : Fin 10, k ≠ r → ¬ IsStableFacet v k := by
    by_cases h0 : ∃ r : Fin 10, IsStableFacet v r
    · obtain ⟨r, hr⟩ := h0
      exact ⟨r, fun k hkr hk => h r k (Ne.symm hkr) hr hk⟩
    · push_neg at h0
      exact ⟨0, fun k _ => h0 k⟩
  obtain ⟨r, hunst⟩ := hexists_r
  obtain ⟨w, hinner, hsum_w, hne0, hneq, hdual_zero⟩ := exists_dual_normals v hv
  have hparent_exists : ∀ k : Fin 10, k ≠ r →
      ∃ j : Fin 10, j ≠ k ∧ inner ℝ (w k) (w k) ≤ inner ℝ (w j) (w k) := by
    intro k hkr
    by_contra hno
    push_neg at hno
    exact hunst k hkr (isStableFacet_of_inner_lt v w hinner hsum_w hne0 hdual_zero k hno)
  let p : Fin 10 → Fin 10 := fun k =>
    if hkr : k = r then r else Classical.choose (hparent_exists k hkr)
  have hpr : p r = r := by simp [p]
  have hp_spec : ∀ k : Fin 10, k ≠ r →
      p k ≠ k ∧ inner ℝ (w k) (w k) ≤ inner ℝ (w (p k)) (w k) := by
    intro k hkr
    dsimp only [p]
    rw [dif_neg hkr]
    exact Classical.choose_spec (hparent_exists k hkr)
  let Φ : Fin 10 → ℝ := fun k => inner ℝ (w k) (w k)
  have hΦ : ∀ k : Fin 10, k ≠ r → Φ k < Φ (p k) := by
    intro k hkr
    obtain ⟨hne_pk, hge⟩ := hp_spec k hkr
    exact norm_sq_lt_of_inner_ge (w k) (w (p k)) (hneq (p k) k hne_pk) hge
  obtain ⟨t, ht_mem, htp, e, he_par⟩ := exists_canon_tree_iso r p Φ hpr hΦ
  have hp_ge : ∀ x : Fin 10, inner ℝ (w x) (w x) ≤ inner ℝ (w (p x)) (w x) := by
    intro x
    by_cases hxr : x = r
    · subst hxr; rw [hpr]
    · exact (hp_spec x hxr).2
  let u : Fin 10 → Fin 9 → ℝ := fun i j => (w (e i)) j
  have hu_sum : ∀ j : Fin 9, ∑ i : Fin 10, u i j = 0 := by
    intro j
    have h1 : ∑ i : Fin 10, u i j = (∑ i : Fin 10, w (e i)) j := by
      simp [u, Finset.sum_apply]
    rw [h1, Equiv.sum_comp e w, hsum_w]
    rfl
  have hu_ne : ∃ i : Fin 10, ∃ j : Fin 9, u i j ≠ 0 := by
    have h0 : w (e 0) ≠ 0 := hne0 (e 0)
    by_contra hall
    push_neg at hall
    apply h0
    ext j
    exact hall 0 j
  have hu_ineq : ∀ k : Fin 9,
      ∑ c : Fin 9, u k.castSucc c * u k.castSucc c ≤
        ∑ c : Fin 9, u ⟨t.toParents.getD k.val 9, htp k.val k.isLt⟩ c * u k.castSucc c := by
    intro k
    have hge := hp_ge (e k.castSucc)
    rw [he_par k, inner_eq_sum, inner_eq_sum] at hge
    exact hge
  exact no_tree_vectors t ht_mem htp u hu_sum hu_ne hu_ineq

/-- **Main Theorem**: There is no monostable homogeneous 9-simplex in ℝ⁹. -/
theorem no_monostable_9_simplex :
    ¬ ∃ v : Fin 10 → EuclideanSpace ℝ (Fin 9), IsMonostable v := by
  rintro ⟨v, hv, k, hk, huniq⟩
  obtain ⟨k₁, k₂, hne, hk₁, hk₂⟩ := at_least_two_stable_facets v hv
  exact hne ((huniq k₁ hk₁).trans (huniq k₂ hk₂).symm)

end Monostable9

-- ===== statement of PR #295155 (verbatim definitions), proved =====
/-! Comparison against the statement proposed in PR #295155 (approved Dec 19, 2026, not yet on main). -/
namespace Phys.monostable_homogeneous_simplex_dimension_nine

noncomputable def centroid (v : Fin 10 → EuclideanSpace ℝ (Fin 9)) :
    EuclideanSpace ℝ (Fin 9) :=
  (1 / 10 : ℝ) • ∑ i : Fin 10, v i

def IsStableFacet (v : Fin 10 → EuclideanSpace ℝ (Fin 9)) (k : Fin 10) : Prop :=
  ∃ w : Fin 10 → ℝ,
    w k = 0 ∧
    (∀ i : Fin 10, i ≠ k → 0 < w i) ∧
    (∑ i : Fin 10, w i = 1) ∧
    (∀ i : Fin 10, i ≠ k → ∀ j : Fin 10, j ≠ k →
      inner ℝ ((∑ m : Fin 10, w m • v m) - centroid v) (v i - v j) = 0)

def IsMonostable (v : Fin 10 → EuclideanSpace ℝ (Fin 9)) : Prop :=
  AffineIndependent ℝ v ∧ ∃! k : Fin 10, IsStableFacet v k

theorem statement :
    ¬ ∃ v : Fin 10 → EuclideanSpace ℝ (Fin 9), IsMonostable v := by
  have hc : centroid = Monostable9.centroid := rfl
  have hs : ∀ v k, IsStableFacet v k ↔ Monostable9.IsStableFacet v k := by
    intro v k
    constructor
    · rintro ⟨w, h1, h2, h3, h4⟩
      refine ⟨_, w, h1, h2, h3, rfl, ?_⟩
      intro i j hi hj
      exact h4 i hi j hj
    · rintro ⟨p, c, h1, h2, h3, h4, h5⟩
      refine ⟨c, h1, h2, h3, ?_⟩
      intro i hi j hj
      rw [← h4]
      exact h5 i j hi hj
  have hm : ∀ v, IsMonostable v ↔ Monostable9.IsMonostable v := by
    intro v
    simp only [IsMonostable, Monostable9.IsMonostable, hs]
  rintro ⟨v, hv⟩
  exact Monostable9.no_monostable_9_simplex ⟨v, (hm v).mp hv⟩

end Phys.monostable_homogeneous_simplex_dimension_nine


