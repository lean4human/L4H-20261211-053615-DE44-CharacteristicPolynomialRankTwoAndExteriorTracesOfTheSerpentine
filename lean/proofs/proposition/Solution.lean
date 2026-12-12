import Target

open Matrix Finset

private def Serp.center (n i : ℕ) : ℚ := (i : ℚ) - ((n : ℚ) - 1) / 2

private def Serp.U (n : ℕ) : Matrix (Fin n) (Fin 2) ℚ :=
  fun i j => if j = 0 then (n : ℚ) * Serp.center n i + ((n : ℚ) ^ 2 + 1) / 2
    else (-1 : ℚ) ^ i.val

private def Serp.V (n : ℕ) : Matrix (Fin 2) (Fin n) ℚ :=
  fun i j => if i = 0 then 1 else Serp.center n j

private theorem Serp.factor (n : ℕ) :
    (serp n).map (Int.cast : ℤ → ℚ) = Serp.U n * Serp.V n := by
  ext i j
  simp only [serp, serpEntry, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Serp.U, Serp.V, ↓reduceIte, show (1 : Fin 2) ≠ 0 from by decide, mul_one]
  rw [neg_one_pow_eq_ite]
  have hp : (i.val + 1) % 2 = 1 ↔ Even i.val := by
    rw [Nat.even_iff]
    omega
  simp only [hp]
  split_ifs <;> simp [Serp.center] <;> ring

private theorem Serp.sum_index (n : ℕ) :
    ∑ i ∈ range n, (i : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

private theorem Serp.sum_index_sq (n : ℕ) :
    ∑ i ∈ range n, (i : ℚ) ^ 2 = (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

private theorem Serp.sum_center (n : ℕ) : ∑ i : Fin n, Serp.center n i = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  simp only [Serp.center, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, Serp.sum_index]
  ring

private theorem Serp.sum_center_sq (n : ℕ) :
    ∑ i : Fin n, Serp.center n i ^ 2 = (n : ℚ) * ((n : ℚ) ^ 2 - 1) / 12 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => Serp.center n i ^ 2)]
  have hexpand (i : ℕ) : Serp.center n i ^ 2 =
      (i : ℚ) ^ 2 - ((n : ℚ) - 1) * (i : ℚ) + (((n : ℚ) - 1) / 2) ^ 2 := by
    unfold Serp.center
    ring
  simp_rw [hexpand, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp only [Serp.sum_index_sq, Serp.sum_index, sum_const, card_range, nsmul_eq_mul]
  ring

private theorem Serp.sum_sign (n : ℕ) : (∑ i : Fin n, (-1 : ℚ) ^ i.val) = (n % 2 : ℕ) := by
  rw [Fin.sum_neg_one_pow]
  split_ifs with h
  · simp [Nat.even_iff.mp h]
  · simp [Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h)]

private theorem Serp.sum_index_sign_even (m : ℕ) :
    ∑ i ∈ range (2 * m), (i : ℚ) * (-1 : ℚ) ^ i = -(m : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih]
      norm_num [pow_succ, pow_mul]
      ring

private theorem Serp.sum_index_sign (n : ℕ) :
    (∑ i ∈ range n, (i : ℚ) * (-1 : ℚ) ^ i) =
      (-(n : ℚ) + (2 * (n : ℚ) - 1) * (n % 2 : ℕ)) / 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [h]
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero h
    rw [Serp.sum_index_sign_even]
    push_cast
    ring
  · rw [h]
    have hn : n = 2 * (n / 2) + 1 := by omega
    generalize n / 2 = m at hn
    rw [hn, sum_range_succ, Serp.sum_index_sign_even]
    norm_num [pow_mul]
    ring

private theorem Serp.sum_center_sign (n : ℕ) :
    (∑ i : Fin n, Serp.center n i * (-1 : ℚ) ^ i.val) =
      -(n : ℚ) * (1 - (n % 2 : ℕ)) / 2 := by
  simp_rw [Serp.center, sub_mul, sum_sub_distrib, ← mul_sum, Serp.sum_sign]
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℚ) * (-1 : ℚ) ^ i), Serp.sum_index_sign]
  ring

private theorem Serp.small (n : ℕ) :
    Serp.V n * Serp.U n =
      !![(n : ℚ) * ((n : ℚ) ^ 2 + 1) / 2, ((n % 2 : ℕ) : ℚ);
        (n : ℚ) ^ 2 * ((n : ℚ) ^ 2 - 1) / 12, -(n : ℚ) * (1 - ((n % 2 : ℕ) : ℚ)) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Serp.U, Serp.V, Serp.sum_sign, Serp.sum_center_sign]
  · rw [sum_add_distrib, ← mul_sum, Serp.sum_center]
    simp
    ring
  · simp_rw [mul_add, show ∀ c : ℚ, c * ((n : ℚ) * c) = (n : ℚ) * c ^ 2 by
        intro c; ring, mul_comm _ (((n : ℚ) ^ 2 + 1) / 2)]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, Serp.sum_center_sq, Serp.sum_center]
    ring

private theorem Serp.small_trace (n : ℕ) : (Serp.V n * Serp.U n).trace = serpT n := by
  rw [Serp.small]
  simp [Matrix.trace, Fin.sum_univ_two, serpT, serpEps]
  ring

private theorem Serp.small_det (n : ℕ) : (Serp.V n * Serp.U n).det = -serpA n := by
  rw [Serp.small, Matrix.det_fin_two_of]
  unfold serpA serpEps
  ring

private theorem Serp.a_pos {n : ℕ} (hn : 2 ≤ n) : 0 < serpA n := by
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  unfold serpA serpEps
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> push_cast
  · norm_num
    positivity
  · have hp : 0 < (n : ℚ) ^ 2 - 1 := by nlinarith
    have he : (3 * (1 + (n : ℚ) ^ 2) - 2 * (2 + (n : ℚ) ^ 2) * 1) =
        (n : ℚ) ^ 2 - 1 := by ring
    rw [he]
    positivity

private theorem Serp.trace_zero_wedge (f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) :
    LinearMap.trace ℚ _ (exteriorPower.map 0 f) = 1 := by
  let e := exteriorPower.zeroEquiv ℚ (Fin 2 → ℚ)
  have he : e.conj (exteriorPower.map 0 f) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have h := DFunLike.congr_fun (exteriorPower.zeroEquiv_naturality f) (e.symm x)
    simpa [e, LinearEquiv.conj_apply] using h
  rw [← LinearMap.trace_conj' _ e, he, LinearMap.trace_id]
  simp

private theorem Serp.trace_one_wedge (f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) :
    LinearMap.trace ℚ _ (exteriorPower.map 1 f) = LinearMap.trace ℚ _ f := by
  let e := exteriorPower.oneEquiv ℚ (Fin 2 → ℚ)
  have he : e.conj (exteriorPower.map 1 f) = f := by
    apply LinearMap.ext
    intro x
    have h := DFunLike.congr_fun (exteriorPower.oneEquiv_naturality f) (e.symm x)
    simpa [e, LinearEquiv.conj_apply] using h
  rw [← LinearMap.trace_conj' _ e, he]

private theorem Serp.trace_two_wedge (f : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ)) :
    LinearMap.trace ℚ _ (exteriorPower.map 2 f) = LinearMap.det f := by
  let b := Pi.basisFun ℚ (Fin 2)
  let detEval : (⋀[ℚ]^2 (Fin 2 → ℚ)) →ₗ[ℚ] ℚ :=
    exteriorPower.alternatingMapLinearEquiv b.det
  have heval (m : Fin 2 → (Fin 2 → ℚ)) :
      detEval (exteriorPower.ιMulti ℚ 2 m) = b.det m :=
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _
  have hdim : Module.finrank ℚ (⋀[ℚ]^2 (Fin 2 → ℚ)) = 1 := by simp
  have hinj : Function.Injective detEval := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdim])).2
    intro x
    refine ⟨x • exteriorPower.ιMulti ℚ 2 b, ?_⟩
    simp [heval, Module.Basis.det_self]
  have hmap : exteriorPower.map 2 f =
      LinearMap.det f • (LinearMap.id : (⋀[ℚ]^2 (Fin 2 → ℚ)) →ₗ[ℚ] _) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro m
    apply hinj
    simp [heval]
    exact b.det_comp f m
  rw [hmap, map_smul, LinearMap.trace_id, hdim]
  simp

private theorem Serp.high_wedge {n k : ℕ} (hk : 3 ≤ k) :
    exteriorPower.map k ((Serp.U n * Serp.V n).toLin') = 0 := by
  have hdim : Module.finrank ℚ (⋀[ℚ]^k (Fin 2 → ℚ)) = 0 := by
    simp [Nat.choose_eq_zero_of_lt (show 2 < k by omega)]
  have : Subsingleton (⋀[ℚ]^k (Fin 2 → ℚ)) := Module.finrank_zero_iff.mp hdim
  rw [Matrix.toLin'_mul, exteriorPower.map_comp]
  apply LinearMap.ext
  intro x
  simp [show exteriorPower.map k ((Serp.V n).toLin') x = 0 from Subsingleton.elim _ _]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  rw [Serp.factor]
  refine ⟨?_, ?_, ?_, fun k hk => Serp.high_wedge hk⟩
  · rw [show (Serp.U n * Serp.V n).charpoly =
        Polynomial.X ^ (n - 2) * (Serp.V n * Serp.U n).charpoly by
        simpa using Matrix.charpoly_mul_comm_of_le (Serp.U n) (Serp.V n) (by simpa using hn),
      Matrix.charpoly_fin_two, Serp.small_trace, Serp.small_det, map_neg]
    ring
  · have hsmall : (Serp.V n * Serp.U n).rank = 2 := by
      rw [Matrix.rank_of_det_ne_zero (by rw [Serp.small_det, neg_ne_zero]; exact (Serp.a_pos hn).ne')]
      simp
    have hlarge := Matrix.rank_mul_le_right (Serp.V n) (Serp.U n)
    rw [hsmall] at hlarge
    have hU : (Serp.U n).rank = 2 := le_antisymm (by simpa using (Serp.U n).rank_le_card_width) hlarge
    have hlimit : (Serp.U n * Serp.V n).rank ≤ 2 :=
      (Matrix.rank_mul_le_left _ _).trans hU.le
    have hright : (Serp.U n * (Serp.V n * Serp.U n)).rank = 2 := by
      rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ (by
        rw [Serp.small_det, neg_ne_zero]; exact (Serp.a_pos hn).ne'), hU]
    have hlower := Matrix.rank_mul_le_left (Serp.U n * Serp.V n) (Serp.U n)
    rw [Matrix.mul_assoc, hright] at hlower
    exact le_antisymm hlimit hlower
  · intro k
    by_cases hk : 3 ≤ k
    · rw [Serp.high_wedge hk]
      simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega]
    · have hswap :
          LinearMap.trace ℚ _ (exteriorPower.map k ((Serp.U n * Serp.V n).toLin')) =
            LinearMap.trace ℚ _ (exteriorPower.map k ((Serp.V n * Serp.U n).toLin')) := by
        simp only [Matrix.toLin'_mul, exteriorPower.map_comp]
        exact LinearMap.trace_comp_comm' _ _
      rw [hswap]
      interval_cases k
      · simpa using Serp.trace_zero_wedge ((Serp.V n * Serp.U n).toLin')
      · rw [Serp.trace_one_wedge, Matrix.trace_toLin'_eq, Serp.small_trace]
        rfl
      · rw [Serp.trace_two_wedge, LinearMap.det_toLin', Serp.small_det]
        rfl
