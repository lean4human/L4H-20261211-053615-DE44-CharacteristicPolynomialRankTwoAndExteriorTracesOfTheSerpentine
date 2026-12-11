import Mathlib

/-- Entry of the serpentine matrix, eq. (matrix) of the source, with 1-based
row `i` and column `j`: `j + n(i-1)` for odd `i`, `n i - j + 1` for even `i`. -/
def serpEntry (n i j : ℕ) : ℤ :=
  if i % 2 = 1 then (j : ℤ) + (n : ℤ) * ((i : ℤ) - 1) else (n : ℤ) * (i : ℤ) - (j : ℤ) + 1

/-- The serpentine matrix `M_n` (Lean indices shifted by one). -/
def serp (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => serpEntry n (i.val + 1) (j.val + 1)

/-- `ε = n mod 2`. -/
def serpEps (n : ℕ) : ℚ := ((n % 2 : ℕ) : ℚ)

/-- `T_n = n(n^2+ε)/2`, eq. (quantities). -/
def serpT (n : ℕ) : ℚ := (n : ℚ) * ((n : ℚ) ^ 2 + serpEps n) / 2

/-- `a_n = n^2/12 (3(1+n^2) - 2(2+n^2) ε)`, eq. (quantities). -/
def serpA (n : ℕ) : ℚ :=
  (n : ℚ) ^ 2 / 12 * (3 * (1 + (n : ℚ) ^ 2) - 2 * (2 + (n : ℚ) ^ 2) * serpEps n)

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ((serp n).map (Int.cast : ℤ → ℚ)).charpoly =
        Polynomial.X ^ (n - 2) *
          (Polynomial.X ^ 2 - Polynomial.C (serpT n) * Polynomial.X - Polynomial.C (serpA n)) ∧
    ((serp n).map (Int.cast : ℤ → ℚ)).rank = 2 ∧
    (∀ k : ℕ,
      LinearMap.trace ℚ (⋀[ℚ]^k (Fin n → ℚ))
          (exteriorPower.map k (Matrix.toLin' ((serp n).map (Int.cast : ℤ → ℚ)))) =
        if k = 0 then 1 else if k = 1 then serpT n else if k = 2 then -serpA n else 0) ∧
    (∀ k : ℕ, 3 ≤ k →
      exteriorPower.map k (Matrix.toLin' ((serp n).map (Int.cast : ℤ → ℚ))) = 0)
