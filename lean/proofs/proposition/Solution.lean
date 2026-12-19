import Target

private lemma diff_length (s : List ℤ) :
    (MuneyGilbreathWidth.difference s).length = s.length - 1 := by
  cases s with
  | nil => rfl
  | cons a t =>
    simp [MuneyGilbreathWidth.difference]

private lemma diff_getElem (s : List ℤ) (i : ℕ)
    (hi : i < (MuneyGilbreathWidth.difference s).length) :
    (MuneyGilbreathWidth.difference s)[i] =
      |s[i + 1]'(by rw [diff_length] at hi; omega) -
        s[i]'(by rw [diff_length] at hi; omega)| := by
  cases s with
  | nil => simp [MuneyGilbreathWidth.difference] at hi
  | cons a t =>
    simp [MuneyGilbreathWidth.difference]

private lemma diff_append_singleton (s : List ℤ) (k : ℤ) (hs : s ≠ []) :
    MuneyGilbreathWidth.difference (s ++ [k]) =
      MuneyGilbreathWidth.difference s ++ [|k - s.getD (s.length - 1) 0|] := by
  apply List.ext_getElem
  · rw [diff_length, List.length_append, List.length_append, diff_length]
    cases s with
    | nil => contradiction
    | cons a t => simp
  · intro i h1 h2
    rw [diff_getElem]
    have hslen : 0 < s.length := List.length_pos_of_ne_nil hs
    have h1' : i < s.length := by
      rw [diff_length, List.length_append] at h1
      simp at h1
      omega
    by_cases hlt : i < s.length - 1
    · have hd : i < (MuneyGilbreathWidth.difference s).length := by
        rw [diff_length]; exact hlt
      rw [List.getElem_append_left hd, diff_getElem]
      have h1a : i + 1 < s.length := by omega
      have h1b : i < s.length := by omega
      simp [List.getElem_append_left h1a, List.getElem_append_left h1b]
    · have hi_eq : i = s.length - 1 := by omega
      have hd : (MuneyGilbreathWidth.difference s).length ≤ i := by
        rw [diff_length]; omega
      rw [List.getElem_append_right hd]
      have hidx : i - (MuneyGilbreathWidth.difference s).length = 0 := by
        rw [diff_length]; omega
      simp only [hidx, List.getElem_singleton]
      have h1a : i + 1 = s.length := by omega
      have h1b : i < s.length := by omega
      rw [List.getElem_append_right (by omega : s.length ≤ i + 1)]
      rw [List.getElem_append_left h1b]
      have hsub : i + 1 - s.length = 0 := by omega
      simp only [hsub, List.getElem_singleton]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : s.length - 1 < s.length)]
      simp [hi_eq]

private lemma row_length (s : List ℤ) (r : ℕ) :
    (MuneyGilbreathWidth.row s r).length = s.length - r := by
  induction r with
  | zero => simp [MuneyGilbreathWidth.row]
  | succ r ih =>
    rw [MuneyGilbreathWidth.row, diff_length, ih]
    omega

private lemma row_succ_getElem (s : List ℤ) (r i : ℕ)
    (hi : i < (MuneyGilbreathWidth.row s (r + 1)).length) :
    (MuneyGilbreathWidth.row s (r + 1))[i] =
      |(MuneyGilbreathWidth.row s r)[i + 1]'(by rw [row_length] at hi ⊢; omega) -
        (MuneyGilbreathWidth.row s r)[i]'(by rw [row_length] at hi ⊢; omega)| := by
  exact diff_getElem (MuneyGilbreathWidth.row s r) i hi

private lemma row_nonneg (s : List ℤ) (r i : ℕ) (hr : 0 < r)
    (hi : i < (MuneyGilbreathWidth.row s r).length) :
    0 ≤ (MuneyGilbreathWidth.row s r)[i] := by
  cases r with
  | zero => omega
  | succ r =>
    rw [row_succ_getElem]
    exact abs_nonneg _

private def extDiag (s : List ℤ) (k : ℤ) : ℕ → ℤ
  | 0 => k
  | r + 1 => |extDiag s k r - (MuneyGilbreathWidth.row s r).getD (s.length - 1 - r) 0|

private lemma row_append_singleton (s : List ℤ) (k : ℤ) (r : ℕ) (hr : r ≤ s.length) :
    MuneyGilbreathWidth.row (s ++ [k]) r = MuneyGilbreathWidth.row s r ++ [extDiag s k r] := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hr' : r < s.length := by omega
    rw [MuneyGilbreathWidth.row, ih (by omega)]
    have hne : MuneyGilbreathWidth.row s r ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [row_length] at this
      simp at this
      omega
    rw [diff_append_singleton _ _ hne]
    rw [row_length]
    have hidx : s.length - r - 1 = s.length - 1 - r := by omega
    rw [hidx]
    rfl

private lemma mem_validExtensions_iff (s : List ℤ) (hs : MuneyGilbreathWidth.isGilbreath s)
    (hlen : 1 ≤ s.length) (k : ℤ) :
    k ∈ MuneyGilbreathWidth.validExtensions s ↔ extDiag s k s.length = 1 := by
  constructor
  · intro hk
    have h := hk s.length (by omega) (by simp)
    rw [row_append_singleton s k s.length le_rfl] at h
    have hemp : MuneyGilbreathWidth.row s s.length = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [row_length]; omega
    rw [hemp] at h
    simpa using h
  · intro h1 r hr hrl
    simp only [List.length_append, List.length_singleton] at hrl
    by_cases hlt : r < s.length
    · rw [row_append_singleton s k r (by omega)]
      have hne : MuneyGilbreathWidth.row s r ≠ [] := by
        intro h
        have := congrArg List.length h
        rw [row_length] at this
        simp at this
        omega
      rw [List.head?_append_of_ne_nil _ hne]
      exact hs r hr hlt
    · have hreq : r = s.length := by omega
      subst hreq
      rw [row_append_singleton s k s.length le_rfl]
      have hemp : MuneyGilbreathWidth.row s s.length = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [row_length]; omega
      rw [hemp]
      simp [h1]

private lemma row_head_eq_one (s : List ℤ) (hs : MuneyGilbreathWidth.isGilbreath s)
    (r : ℕ) (hr : 0 < r) (hrl : r < s.length) :
    (MuneyGilbreathWidth.row s r)[0]'(by rw [row_length]; omega) = 1 := by
  have h := hs r hr hrl
  rw [List.head?_eq_getElem?] at h
  rw [List.getElem?_eq_getElem (by rw [row_length]; omega)] at h
  exact Option.some.inj h

private lemma row_even_and_le (s : List ℤ) (hs : MuneyGilbreathWidth.isGilbreath s) :
    ∀ i : ℕ, 1 ≤ i → ∀ r : ℕ, 1 ≤ r →
      (h : i < (MuneyGilbreathWidth.row s r).length) →
      (2 : ℤ) ∣ (MuneyGilbreathWidth.row s r)[i] ∧
        (MuneyGilbreathWidth.row s r)[i] ≤ (2 : ℤ) ^ i := by
  intro i
  induction i with
  | zero => intro hi; omega
  | succ i ih =>
    intro _ r hr h
    have hlen : r + (i + 1) < s.length := by rw [row_length] at h; omega
    cases i with
    | zero =>
      have h1 : (MuneyGilbreathWidth.row s (r + 1))[0]'(by rw [row_length]; omega) = 1 :=
        row_head_eq_one s hs (r + 1) (by omega) (by omega)
      rw [row_succ_getElem] at h1
      have h0 : (MuneyGilbreathWidth.row s r)[0]'(by omega) = 1 :=
        row_head_eq_one s hs r (by omega) (by omega)
      rw [h0] at h1
      have hnn : 0 ≤ (MuneyGilbreathWidth.row s r)[1]'h :=
        row_nonneg s r 1 (by omega) h
      simp only [zero_add] at h1
      have hcases : (MuneyGilbreathWidth.row s r)[1] = 0 ∨ (MuneyGilbreathWidth.row s r)[1] = 2 := by
        rcases eq_or_eq_neg_of_abs_eq h1 with hpos | hneg <;> omega
      rcases hcases with h0' | h2'
      · rw [h0']; exact ⟨⟨0, by ring⟩, by norm_num⟩
      · rw [h2']; exact ⟨⟨1, by ring⟩, by norm_num⟩
    | succ i' =>
      have hprev := ih (by omega) r hr (by rw [row_length]; omega)
      have hnext := ih (by omega) (r + 1) (by omega) (by rw [row_length]; omega)
      have hdiff : (MuneyGilbreathWidth.row s (r + 1))[i' + 1]'(by rw [row_length]; omega) =
          |(MuneyGilbreathWidth.row s r)[i' + 2] -
            (MuneyGilbreathWidth.row s r)[i' + 1]'(by rw [row_length]; omega)| :=
        row_succ_getElem s r (i' + 1) (by rw [row_length]; omega)
      have heven : (2 : ℤ) ∣ (MuneyGilbreathWidth.row s r)[i' + 2] := by
        rcases hprev.1 with ⟨a, ha⟩
        rcases hnext.1 with ⟨b, hb⟩
        rw [hdiff] at hb
        rcases abs_cases ((MuneyGilbreathWidth.row s r)[i' + 2] -
          (MuneyGilbreathWidth.row s r)[i' + 1]'(by rw [row_length]; omega)) with
          ⟨habs, _⟩ | ⟨habs, _⟩
        · refine ⟨a + b, ?_⟩; linarith
        · refine ⟨a - b, ?_⟩; linarith
      have hle : (MuneyGilbreathWidth.row s r)[i' + 2] ≤ (2 : ℤ) ^ (i' + 2) := by
        have habs : (MuneyGilbreathWidth.row s r)[i' + 2] -
            (MuneyGilbreathWidth.row s r)[i' + 1]'(by rw [row_length]; omega) ≤
            (MuneyGilbreathWidth.row s (r + 1))[i' + 1]'(by rw [row_length]; omega) := by
          rw [hdiff]; exact le_abs_self _
        have hpow : (2 : ℤ) ^ (i' + 2) = (2 : ℤ) ^ (i' + 1) + (2 : ℤ) ^ (i' + 1) := by ring
        linarith [hprev.2, hnext.2]
      exact ⟨heven, hle⟩

private lemma row_eq_pow_backward (s : List ℤ) (hs : MuneyGilbreathWidth.isGilbreath s)
    (i : ℕ) (hi : 1 ≤ i) (h : i < (MuneyGilbreathWidth.row s 1).length)
    (heq : (MuneyGilbreathWidth.row s 1)[i] = (2 : ℤ) ^ i) :
    ∀ j : ℕ, (hj : j ≤ i) →
      (MuneyGilbreathWidth.row s 1)[j]'(by omega) = (2 : ℤ) ^ j := by
  induction i with
  | zero => omega
  | succ i ih =>
    intro j hj
    by_cases hjeq : j = i + 1
    · subst hjeq; exact heq
    · cases i with
      | zero =>
        have hj0 : j = 0 := by omega
        subst hj0
        have := row_head_eq_one s hs 1 (by omega) (by rw [row_length] at h; omega)
        simpa using this
      | succ i' =>
        have hprev := (row_even_and_le s hs (i' + 1) (by omega) 1 le_rfl (by omega)).2
        have hnext := (row_even_and_le s hs (i' + 1) (by omega) 2 (by omega)
          (by rw [row_length] at h ⊢; omega)).2
        have hdiff : (MuneyGilbreathWidth.row s 2)[i' + 1]'(by rw [row_length] at h ⊢; omega) =
            |(MuneyGilbreathWidth.row s 1)[i' + 2] -
              (MuneyGilbreathWidth.row s 1)[i' + 1]'(by omega)| :=
          row_succ_getElem s 1 (i' + 1) (by rw [row_length] at h ⊢; omega)
        have habs : (MuneyGilbreathWidth.row s 1)[i' + 2] -
            (MuneyGilbreathWidth.row s 1)[i' + 1]'(by omega) ≤
            (MuneyGilbreathWidth.row s 2)[i' + 1]'(by rw [row_length] at h ⊢; omega) := by
          rw [hdiff]; exact le_abs_self _
        have hpow : (2 : ℤ) ^ (i' + 2) = (2 : ℤ) ^ (i' + 1) + (2 : ℤ) ^ (i' + 1) := by ring
        have hi_eq : (MuneyGilbreathWidth.row s 1)[i' + 1]'(by omega) = (2 : ℤ) ^ (i' + 1) := by
          linarith
        exact ih (by omega) (by omega) hi_eq j (by omega)

private lemma extDiag_even_and_le (s : List ℤ) (hs : MuneyGilbreathWidth.isGilbreath s)
    (n : ℕ) (hn : 2 ≤ n) (hlen : s.length = n) (k : ℤ) (hk : extDiag s k n = 1) :
    ∀ d : ℕ, 1 ≤ d → d ≤ n - 1 →
      0 ≤ extDiag s k (n - d) ∧
      (2 : ℤ) ∣ extDiag s k (n - d) ∧
      extDiag s k (n - d) ≤ (2 : ℤ) ^ d := by
  intro d
  induction d with
  | zero => intro h1; omega
  | succ d ih =>
    intro _ hd
    cases d with
    | zero =>
      have hstep : extDiag s k n = |extDiag s k (n - 1) -
          (MuneyGilbreathWidth.row s (n - 1)).getD (s.length - 1 - (n - 1)) 0| := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this]
        rfl
      rw [hk] at hstep
      have hget : (MuneyGilbreathWidth.row s (n - 1)).getD (s.length - 1 - (n - 1)) 0 = 1 := by
        have hidx : s.length - 1 - (n - 1) = 0 := by omega
        rw [hidx, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [row_length]; omega)]
        simp [row_head_eq_one s hs (n - 1) (by omega) (by omega)]
      rw [hget] at hstep
      have hcases : extDiag s k (n - 1) = 0 ∨ extDiag s k (n - 1) = 2 := by
        rcases eq_or_eq_neg_of_abs_eq hstep.symm with hpos | hneg <;> omega
      rcases hcases with h0 | h2
      · rw [h0]; exact ⟨by omega, ⟨0, by ring⟩, by norm_num⟩
      · rw [h2]; exact ⟨by omega, ⟨1, by ring⟩, by norm_num⟩
    | succ d' =>
      have hih := ih (by omega) (by omega)
      have hr_eq : n - (d' + 1) = (n - (d' + 2)) + 1 := by omega
      have hstep : extDiag s k (n - (d' + 1)) =
          |extDiag s k (n - (d' + 2)) -
            (MuneyGilbreathWidth.row s (n - (d' + 2))).getD (s.length - 1 - (n - (d' + 2))) 0| := by
        conv_lhs => rw [hr_eq]
        rfl
      have hnn : 0 ≤ extDiag s k (n - (d' + 2)) := by
        have hpos : 1 ≤ n - (d' + 2) := by omega
        cases hm : n - (d' + 2) with
        | zero => omega
        | succ m => exact abs_nonneg _
      have hidx : s.length - 1 - (n - (d' + 2)) = d' + 1 := by omega
      have hbound_idx : d' + 1 < (MuneyGilbreathWidth.row s (n - (d' + 2))).length := by
        rw [row_length]; omega
      have hget : (MuneyGilbreathWidth.row s (n - (d' + 2))).getD
          (s.length - 1 - (n - (d' + 2))) 0 =
          (MuneyGilbreathWidth.row s (n - (d' + 2)))[d' + 1]'hbound_idx := by
        rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbound_idx]
        rfl
      rw [hget] at hstep
      have hrow := row_even_and_le s hs (d' + 1) (by omega) (n - (d' + 2)) (by omega) hbound_idx
      have heven : (2 : ℤ) ∣ extDiag s k (n - (d' + 2)) := by
        rcases hrow.1 with ⟨a, ha⟩
        rcases hih.2.1 with ⟨b, hb⟩
        rw [hstep] at hb
        rcases abs_cases (extDiag s k (n - (d' + 2)) -
          (MuneyGilbreathWidth.row s (n - (d' + 2)))[d' + 1]'hbound_idx) with
          ⟨habs, _⟩ | ⟨habs, _⟩
        · refine ⟨a + b, ?_⟩; linarith
        · refine ⟨a - b, ?_⟩; linarith
      have hle : extDiag s k (n - (d' + 2)) ≤ (2 : ℤ) ^ (d' + 2) := by
        have habs : extDiag s k (n - (d' + 2)) -
            (MuneyGilbreathWidth.row s (n - (d' + 2)))[d' + 1]'hbound_idx ≤
            extDiag s k (n - (d' + 1)) := by
          rw [hstep]; exact le_abs_self _
        have hpow : (2 : ℤ) ^ (d' + 2) = (2 : ℤ) ^ (d' + 1) + (2 : ℤ) ^ (d' + 1) := by ring
        linarith [hrow.2, hih.2.2]
      exact ⟨hnn, heven, hle⟩

private def extFinset (s : List ℤ) (n : ℕ) : Finset ℤ :=
  (Finset.range (2 ^ (n - 1) + 1)).image
    (fun m : ℕ => s.getD (n - 1) 0 - (2 : ℤ) ^ (n - 1) + 2 * (m : ℤ))

private lemma card_extFinset (s : List ℤ) (n : ℕ) :
    (extFinset s n).card = 2 ^ (n - 1) + 1 := by
  unfold extFinset
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range _
  · intro a b hab
    have h' : (a : ℤ) = (b : ℤ) := by linarith
    exact Int.ofNat.inj h'

private lemma validExtensions_subset_extFinset (s : List ℤ) (n : ℕ) (hn : 2 ≤ n)
    (hs : MuneyGilbreathWidth.isGilbreath s) (hlen : s.length = n) :
    MuneyGilbreathWidth.validExtensions s ⊆ (extFinset s n : Set ℤ) := by
  intro k hk
  rw [mem_validExtensions_iff s hs (by omega)] at hk
  rw [hlen] at hk
  have h1 := extDiag_even_and_le s hs n hn hlen k hk (n - 1) (by omega) le_rfl
  have hsub : n - (n - 1) = 1 := by omega
  rw [hsub] at h1
  have hstep : extDiag s k 1 = |k - s.getD (n - 1) 0| := by
    have : s.length - 1 - 0 = n - 1 := by omega
    simp only [extDiag, MuneyGilbreathWidth.row, this]
  rw [hstep] at h1
  rcases h1 with ⟨_, ⟨t, ht⟩, hle⟩
  have hdif_even : (2 : ℤ) ∣ (k - s.getD (n - 1) 0 + (2 : ℤ) ^ (n - 1)) := by
    have hpow_even : (2 : ℤ) ∣ (2 : ℤ) ^ (n - 1) := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, pow_succ]
      exact dvd_mul_left 2 _
    rcases hpow_even with ⟨p, hp⟩
    rcases abs_cases (k - s.getD (n - 1) 0) with ⟨habs, _⟩ | ⟨habs, _⟩
    · refine ⟨t + p, ?_⟩; linarith
    · refine ⟨p - t, ?_⟩; linarith
  have hlo : -(2 : ℤ) ^ (n - 1) ≤ k - s.getD (n - 1) 0 := by
    have := neg_abs_le (k - s.getD (n - 1) 0); linarith
  have hhi : k - s.getD (n - 1) 0 ≤ (2 : ℤ) ^ (n - 1) := by
    have := le_abs_self (k - s.getD (n - 1) 0); linarith
  rcases hdif_even with ⟨q, hq⟩
  have hqnn : 0 ≤ q := by linarith
  have hqle : q ≤ (2 : ℤ) ^ (n - 1) := by linarith
  simp only [Finset.mem_coe, extFinset, Finset.mem_image, Finset.mem_range]
  refine ⟨q.toNat, ?_, ?_⟩
  · have hqcast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hqnn
    have hle' : (q.toNat : ℤ) ≤ ((2 ^ (n - 1) : ℕ) : ℤ) := by
      push_cast; linarith
    have : q.toNat ≤ 2 ^ (n - 1) := Int.ofNat_le.mp hle'
    omega
  · have hqcast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hqnn
    linarith

private lemma pairwise_lt_getElem (s : List ℤ) (hp : s.Pairwise (fun x y => x < y))
    (i : ℕ) (hi : i + 1 < s.length) : s[i]'(by omega) < s[i + 1] := by
  exact List.pairwise_iff_getElem.mp hp i (i + 1) (by omega) hi (by omega)

private lemma eq_doubling_of_row1_eq (s : List ℤ) (n : ℕ) (hn : 2 ≤ n)
    (hadm : MuneyGilbreathWidth.admissible n s)
    (hrow1 : ∀ j : ℕ, (hj : j < n - 1) →
      (MuneyGilbreathWidth.row s 1)[j]'(by rw [row_length, hadm.1]; omega) = (2 : ℤ) ^ j) :
    s = MuneyGilbreathWidth.doubling n := by
  apply List.ext_getElem
  · rw [hadm.1]; simp [MuneyGilbreathWidth.doubling]
  · intro i h1 h2
    simp only [MuneyGilbreathWidth.doubling, List.getElem_map, List.getElem_range]
    induction i with
    | zero =>
      rcases hadm.2.2.1 with ⟨tail, htail⟩
      simp [htail]
    | succ i ih =>
      have hih := ih (by omega) (by omega)
      have hlt : s[i]'(by omega) < s[i + 1] :=
        pairwise_lt_getElem s hadm.2.1 i h1
      have hr1 := hrow1 i (by rw [hadm.1] at h1; omega)
      have hi_n : i + 1 < n := by rw [← hadm.1]; exact h1
      have hdiff : (MuneyGilbreathWidth.row s 1)[i]'(by rw [row_length, hadm.1]; omega) =
          |s[i + 1] - s[i]'(by omega)| :=
        row_succ_getElem s 0 i (by rw [row_length, hadm.1]; omega)
      rw [hdiff, abs_of_pos (by linarith)] at hr1
      have hpow : (2 : ℤ) ^ (i + 1) + 1 = ((2 : ℤ) ^ i + 1) + (2 : ℤ) ^ i := by ring
      linarith

private lemma doubling_row (n r : ℕ) (hr : 1 ≤ r) (hrl : r < n) :
    MuneyGilbreathWidth.row (MuneyGilbreathWidth.doubling n) r =
      (List.range (n - r)).map (fun i => (2 : ℤ) ^ i) := by
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      apply List.ext_getElem
      · rw [row_length, MuneyGilbreathWidth.doubling, List.length_map, List.length_range,
          List.length_map, List.length_range]
      · intro i h1 h2
        rw [row_succ_getElem]
        simp only [MuneyGilbreathWidth.row, MuneyGilbreathWidth.doubling,
          List.getElem_map, List.getElem_range]
        have hsub : (2 : ℤ) ^ (i + 1) + 1 - ((2 : ℤ) ^ i + 1) = (2 : ℤ) ^ i := by ring
        rw [hsub, abs_of_nonneg (by positivity)]
    | succ r' =>
      have hih := ih (by omega) (by omega)
      apply List.ext_getElem
      · rw [row_length, MuneyGilbreathWidth.doubling, List.length_map, List.length_range,
          List.length_map, List.length_range]
      · intro i h1 h2
        rw [row_succ_getElem]
        simp only [hih, List.getElem_map, List.getElem_range]
        have hsub : (2 : ℤ) ^ (i + 1) - (2 : ℤ) ^ i = (2 : ℤ) ^ i := by ring
        rw [hsub, abs_of_nonneg (by positivity)]

private lemma doubling_admissible (n : ℕ) (hn : 2 ≤ n) :
    MuneyGilbreathWidth.admissible n (MuneyGilbreathWidth.doubling n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [MuneyGilbreathWidth.doubling]
  · rw [MuneyGilbreathWidth.doubling, List.pairwise_map]
    refine List.pairwise_lt_range.imp ?_
    intro a b hab
    have hpow : (2 : ℤ) ^ a < (2 : ℤ) ^ b :=
      pow_lt_pow_right₀ (by norm_num) hab
    linarith
  · refine ⟨(List.range (n - 2)).map (fun i => (2 : ℤ) ^ (i + 2) + 1), ?_⟩
    apply List.ext_getElem
    · simp [MuneyGilbreathWidth.doubling]; omega
    · intro i h1 h2
      simp only [MuneyGilbreathWidth.doubling, List.getElem_map, List.getElem_range]
      match i with
      | 0 => simp
      | 1 => simp
      | k + 2 =>
        simp [add_comm]
  · intro r hr hrl
    rw [MuneyGilbreathWidth.doubling, List.length_map, List.length_range] at hrl
    rw [doubling_row n r hr hrl]
    have hpos : 0 < n - r := by omega
    cases hm : n - r with
    | zero => omega
    | succ m =>
      rw [List.range_eq_range', List.range'_succ]
      simp

private lemma extDiag_doubling_step (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : m ≤ 2 ^ (n - 1)) :
    ∀ r : ℕ, 1 ≤ r → r ≤ n - 1 →
      0 ≤ extDiag (MuneyGilbreathWidth.doubling n) (2 * (m : ℤ) + 1) r ∧
      (2 : ℤ) ∣ extDiag (MuneyGilbreathWidth.doubling n) (2 * (m : ℤ) + 1) r ∧
      extDiag (MuneyGilbreathWidth.doubling n) (2 * (m : ℤ) + 1) r ≤ (2 : ℤ) ^ (n - r) := by
  intro r
  induction r with
  | zero => intro h1; omega
  | succ r ih =>
    intro _ hr
    cases r with
    | zero =>
      have hlen : (MuneyGilbreathWidth.doubling n).length = n := by
        simp [MuneyGilbreathWidth.doubling]
      have hget : (MuneyGilbreathWidth.row (MuneyGilbreathWidth.doubling n) 0).getD
          ((MuneyGilbreathWidth.doubling n).length - 1 - 0) 0 = (2 : ℤ) ^ (n - 1) + 1 := by
        rw [hlen, MuneyGilbreathWidth.row, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [hlen]; omega)]
        simp [MuneyGilbreathWidth.doubling]
      simp only [extDiag, hget]
      have hsub : 2 * (m : ℤ) + 1 - ((2 : ℤ) ^ (n - 1) + 1) = 2 * (m : ℤ) - (2 : ℤ) ^ (n - 1) := by ring
      rw [hsub]
      refine ⟨abs_nonneg _, ?_, ?_⟩
      · have hpe : (2 : ℤ) ∣ (2 : ℤ) ^ (n - 1) := by
          have : n - 1 = (n - 2) + 1 := by omega
          rw [this, pow_succ]; exact dvd_mul_left 2 _
        rcases hpe with ⟨p, hp⟩
        rcases abs_cases (2 * (m : ℤ) - (2 : ℤ) ^ (n - 1)) with ⟨habs, _⟩ | ⟨habs, _⟩
        · refine ⟨(m : ℤ) - p, ?_⟩; linarith
        · refine ⟨p - (m : ℤ), ?_⟩; linarith
      · rw [abs_le]
        have hm' : (m : ℤ) ≤ (2 : ℤ) ^ (n - 1) := by exact_mod_cast hm
        constructor <;> linarith
    | succ r' =>
      have hih := ih (by omega) (by omega)
      have hlen : (MuneyGilbreathWidth.doubling n).length = n := by
        simp [MuneyGilbreathWidth.doubling]
      have hget : (MuneyGilbreathWidth.row (MuneyGilbreathWidth.doubling n) (r' + 1)).getD
          ((MuneyGilbreathWidth.doubling n).length - 1 - (r' + 1)) 0 =
          (2 : ℤ) ^ (n - (r' + 2)) := by
        rw [hlen, doubling_row n (r' + 1) (by omega) (by omega)]
        have hidx : n - 1 - (r' + 1) = n - (r' + 2) := by omega
        rw [hidx, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp; omega)]
        simp
      have hstep : extDiag (MuneyGilbreathWidth.doubling n) (2 * (m : ℤ) + 1) (r' + 2) =
          |extDiag (MuneyGilbreathWidth.doubling n) (2 * (m : ℤ) + 1) (r' + 1) -
            (2 : ℤ) ^ (n - (r' + 2))| := by
        simp only [extDiag, hget]
      rw [hstep]
      refine ⟨abs_nonneg _, ?_, ?_⟩
      · have hpe : (2 : ℤ) ∣ (2 : ℤ) ^ (n - (r' + 2)) := by
          have : n - (r' + 2) = (n - (r' + 3)) + 1 := by omega
          rw [this, pow_succ]; exact dvd_mul_left 2 _
        rcases hpe with ⟨p, hp⟩
        rcases hih.2.1 with ⟨q, hq⟩
        rcases abs_cases (extDiag (MuneyGilbreathWidth.doubling n) (2 * (m : ℤ) + 1) (r' + 1) -
          (2 : ℤ) ^ (n - (r' + 2))) with ⟨habs, _⟩ | ⟨habs, _⟩
        · refine ⟨q - p, ?_⟩; linarith
        · refine ⟨p - q, ?_⟩; linarith
      · rw [abs_le]
        have hpow : (2 : ℤ) ^ (n - (r' + 1)) = (2 : ℤ) ^ (n - (r' + 2)) + (2 : ℤ) ^ (n - (r' + 2)) := by
          have : n - (r' + 1) = (n - (r' + 2)) + 1 := by omega
          rw [this, pow_succ]; ring
        constructor <;> linarith [hih.1, hih.2.2]

private lemma doubling_validExtensions_eq (n : ℕ) (hn : 2 ≤ n) :
    MuneyGilbreathWidth.validExtensions (MuneyGilbreathWidth.doubling n) =
      (extFinset (MuneyGilbreathWidth.doubling n) n : Set ℤ) := by
  have hadm := doubling_admissible n hn
  apply Set.Subset.antisymm
  · exact validExtensions_subset_extFinset _ n hn hadm.2.2.2 hadm.1
  · intro k hk
    rw [mem_validExtensions_iff _ hadm.2.2.2 (by rw [hadm.1]; omega)]
    rw [hadm.1]
    simp only [Finset.mem_coe, extFinset, Finset.mem_image, Finset.mem_range] at hk
    rcases hk with ⟨m, hm, rfl⟩
    have hget0 : (MuneyGilbreathWidth.doubling n).getD (n - 1) 0 = (2 : ℤ) ^ (n - 1) + 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hadm.1]; omega)]
      simp [MuneyGilbreathWidth.doubling]
    rw [hget0]
    have hk_eq : (2 : ℤ) ^ (n - 1) + 1 - (2 : ℤ) ^ (n - 1) + 2 * (m : ℤ) = 2 * (m : ℤ) + 1 := by
      ring
    rw [hk_eq]
    have hlast := extDiag_doubling_step n hn m (by omega) (n - 1) (by omega) le_rfl
    have hsub : n - (n - 1) = 1 := by omega
    rw [hsub, pow_one] at hlast
    have hstep : extDiag (MuneyGilbreathWidth.doubling n) (2 * (m : ℤ) + 1) n =
        |extDiag (MuneyGilbreathWidth.doubling n) (2 * (m : ℤ) + 1) (n - 1) -
          (MuneyGilbreathWidth.row (MuneyGilbreathWidth.doubling n) (n - 1)).getD
            ((MuneyGilbreathWidth.doubling n).length - 1 - (n - 1)) 0| := by
      have h' : extDiag (MuneyGilbreathWidth.doubling n) (2 * (m : ℤ) + 1) ((n - 1) + 1) =
          |extDiag (MuneyGilbreathWidth.doubling n) (2 * (m : ℤ) + 1) (n - 1) -
            (MuneyGilbreathWidth.row (MuneyGilbreathWidth.doubling n) (n - 1)).getD
              ((MuneyGilbreathWidth.doubling n).length - 1 - (n - 1)) 0| := rfl
      rwa [show (n - 1) + 1 = n by omega] at h'
    rw [hstep]
    have hget1 : (MuneyGilbreathWidth.row (MuneyGilbreathWidth.doubling n) (n - 1)).getD
        ((MuneyGilbreathWidth.doubling n).length - 1 - (n - 1)) 0 = 1 := by
      rw [hadm.1]
      have hidx : n - 1 - (n - 1) = 0 := by omega
      rw [hidx, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [row_length, hadm.1]; omega)]
      simp [row_head_eq_one _ hadm.2.2.2 (n - 1) (by omega) (by rw [hadm.1]; omega)]
    rw [hget1]
    rcases hlast with ⟨hnn, ⟨q, hq⟩, hle⟩
    have hqcases : q = 0 ∨ q = 1 := by omega
    rcases hqcases with rfl | rfl <;> simp [hq]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have hadm := doubling_admissible n hn
  refine ⟨hadm, ?_, ?_⟩
  · rw [doubling_validExtensions_eq n hn, Set.ncard_coe_finset, card_extFinset]
  · intro s hs
    have hsub := validExtensions_subset_extFinset s n hn hs.2.2.2 hs.1
    have hfin : (MuneyGilbreathWidth.validExtensions s).Finite :=
      (extFinset s n).finite_toSet.subset hsub
    have hcard : (MuneyGilbreathWidth.validExtensions s).ncard ≤ 2 ^ (n - 1) + 1 := by
      calc (MuneyGilbreathWidth.validExtensions s).ncard
          ≤ (extFinset s n : Set ℤ).ncard := Set.ncard_le_ncard hsub (extFinset s n).finite_toSet
        _ = (extFinset s n).card := Set.ncard_coe_finset _
        _ = 2 ^ (n - 1) + 1 := card_extFinset s n
    refine ⟨hfin, hcard, ?_⟩
    intro heq
    have hset_eq : MuneyGilbreathWidth.validExtensions s = (extFinset s n : Set ℤ) := by
      apply Set.eq_of_subset_of_ncard_le hsub _ (extFinset s n).finite_toSet
      rw [Set.ncard_coe_finset, card_extFinset, heq]
    by_cases hn2 : n = 2
    · subst hn2
      rcases hs.2.2.1 with ⟨tail, htail⟩
      have ht : tail = [] := by
        have := hs.1
        rw [htail] at this
        simp at this
        exact this
      subst ht
      rw [htail]
      decide
    · have hn3 : 3 ≤ n := by omega
      set kmax : ℤ := s.getD (n - 1) 0 + (2 : ℤ) ^ (n - 1)
      have hkmax_mem : kmax ∈ MuneyGilbreathWidth.validExtensions s := by
        rw [hset_eq]
        simp only [Finset.mem_coe, extFinset, Finset.mem_image, Finset.mem_range]
        refine ⟨2 ^ (n - 1), by omega, ?_⟩
        push_cast
        ring
      rw [mem_validExtensions_iff s hs.2.2.2 (by rw [hs.1]; omega), hs.1] at hkmax_mem
      have h1_eq : extDiag s kmax 1 = (2 : ℤ) ^ (n - 1) := by
        have hidx : s.length - 1 - 0 = n - 1 := by rw [hs.1]; omega
        simp only [extDiag, MuneyGilbreathWidth.row, hidx, kmax]
        have hsub' : s.getD (n - 1) 0 + (2 : ℤ) ^ (n - 1) - s.getD (n - 1) 0 =
            (2 : ℤ) ^ (n - 1) := by ring
        rw [hsub', abs_of_nonneg (by positivity)]
      have h2_le := (extDiag_even_and_le s hs.2.2.2 n hn hs.1 kmax hkmax_mem (n - 2)
        (by omega) (by omega)).2.2
      have hsub2 : n - (n - 2) = 2 := by omega
      rw [hsub2] at h2_le
      have hstep2 : extDiag s kmax 2 =
          |extDiag s kmax 1 - (MuneyGilbreathWidth.row s 1).getD (s.length - 1 - 1) 0| := rfl
      have hbound : n - 2 < (MuneyGilbreathWidth.row s 1).length := by
        rw [row_length, hs.1]; omega
      have hget1 : (MuneyGilbreathWidth.row s 1).getD (s.length - 1 - 1) 0 =
          (MuneyGilbreathWidth.row s 1)[n - 2]'hbound := by
        have hidx : s.length - 1 - 1 = n - 2 := by rw [hs.1]; omega
        rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbound]
        rfl
      rw [hget1, h1_eq] at hstep2
      have hrow_le := (row_even_and_le s hs.2.2.2 (n - 2) (by omega) 1 le_rfl hbound).2
      have habs : (2 : ℤ) ^ (n - 1) - (MuneyGilbreathWidth.row s 1)[n - 2]'hbound ≤
          extDiag s kmax 2 := by
        rw [hstep2]; exact le_abs_self _
      have hpow : (2 : ℤ) ^ (n - 1) = (2 : ℤ) ^ (n - 2) + (2 : ℤ) ^ (n - 2) := by
        have : n - 1 = (n - 2) + 1 := by omega
        rw [this, pow_succ]; ring
      have hrow_eq : (MuneyGilbreathWidth.row s 1)[n - 2]'hbound = (2 : ℤ) ^ (n - 2) := by
        linarith
      apply eq_doubling_of_row1_eq s n hn hs
      intro j hj
      exact row_eq_pow_backward s hs.2.2.2 (n - 2) (by omega) hbound hrow_eq j (by omega)
