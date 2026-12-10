import Mathlib

/-- One row of adjacent absolute differences. -/
def MuneyGilbreathWidth.difference (s : List ℤ) : List ℤ :=
  List.zipWith (fun x y => |y - x|) s s.tail

/-- The input is row zero. Each later row is the difference of the preceding row. -/
def MuneyGilbreathWidth.row (s : List ℤ) : ℕ → List ℤ
  | 0 => s
  | r + 1 => MuneyGilbreathWidth.difference (MuneyGilbreathWidth.row s r)

/-- The leftmost entry is one in every positive row of the triangle. -/
def MuneyGilbreathWidth.isGilbreath (s : List ℤ) : Prop :=
  ∀ r : ℕ, 0 < r → r < s.length → (MuneyGilbreathWidth.row s r).head? = some 1

/-- The family of length-n strictly increasing Gilbreath lists beginning with 2 and 3. -/
def MuneyGilbreathWidth.admissible (n : ℕ) (s : List ℤ) : Prop :=
  s.length = n ∧ s.Pairwise (fun x y => x < y) ∧
    (∃ tail : List ℤ, s = 2 :: 3 :: tail) ∧ MuneyGilbreathWidth.isGilbreath s

/-- All integer values whose append preserves the Gilbreath condition. -/
def MuneyGilbreathWidth.validExtensions (s : List ℤ) : Set ℤ :=
  {k | MuneyGilbreathWidth.isGilbreath (s ++ [k])}

/-- The doubling sequence, with index i corresponding to source position i + 1. -/
def MuneyGilbreathWidth.doubling (n : ℕ) : List ℤ :=
  (List.range n).map (fun i => (2 : ℤ) ^ i + 1)

/-- Muney's Conjecture 30, including attainment and uniqueness at each length. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    MuneyGilbreathWidth.admissible n (MuneyGilbreathWidth.doubling n) ∧
    (MuneyGilbreathWidth.validExtensions (MuneyGilbreathWidth.doubling n)).ncard =
      2 ^ (n - 1) + 1 ∧
    ∀ s : List ℤ, MuneyGilbreathWidth.admissible n s →
      (MuneyGilbreathWidth.validExtensions s).Finite ∧
      (MuneyGilbreathWidth.validExtensions s).ncard ≤ 2 ^ (n - 1) + 1 ∧
      ((MuneyGilbreathWidth.validExtensions s).ncard = 2 ^ (n - 1) + 1 →
        s = MuneyGilbreathWidth.doubling n)
