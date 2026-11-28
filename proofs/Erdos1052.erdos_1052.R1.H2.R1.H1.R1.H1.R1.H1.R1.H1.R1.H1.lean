import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
The frontier search adapts PRs #42246, #42256 and #42264. The mandatory
simple prime 5 lemma is from PR #42084. This search starts at the common
support {5, 31, 61} and tests the full odd-exponent branch.
-/

namespace OMA.P_Erdos1052_z3_e5_odd_frontier

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen mersenne_bound one_le_fact3 two_le_fact3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

set_option maxHeartbeats 2400000 in
theorem must_five {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (hm : 10 ≤ m)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p) :
    5 ∈ P := by
  classical
  by_contra! h
  let C : Finset ℕ := {11,17,23,47}
  let B := fun p : ℕ => if p = 3 then (1 : ℚ) else if p ∈ C then
    (1+1/(p:ℚ)) * ((4*p:ℚ)/(4*p-2)) else ((p:ℚ)+1)/(p-1)
  have hb {p : ℕ} (hp : p ∈ P) : 1 + 1/(p:ℚ) ≤ B p ∧ B p ≤ ((p:ℚ)+1)/(p-1) := by
    have hp3 : p ≠ 3 := fun e => h3 (e ▸ hp)
    simp only [B,if_neg hp3]
    split_ifs with hc
    · simp only [C,Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> norm_num
    · exact ⟨one_add_le_B (hP _ hp).1.two_le,le_rfl⟩
  have h4 {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p+1)
      (hne : B c ≠ ((c:ℚ)+1)/(c-1)) : (1+1/(c:ℚ))*B p ≤ B c := by
    have hc3 : c ≠ 3 := fun e => h3 (e ▸ hc)
    have hcC : c ∈ C := by by_contra hh; exact hne (by simp [B,hc3,hh])
    have hl : 4*c-1 ≤ p := by
      have hcc := (hP _ hc).1
      have hpp := (hP _ hp).1
      have hp2 := (hP _ hp).2
      have hdbl := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le hcc (hP _ hc).2 hpp hp2 hd
      simp only [C,Finset.mem_insert,Finset.mem_singleton] at hcC
      have hodd := hpp.eq_two_or_odd.resolve_left hp2
      obtain ⟨k,hk⟩ := hd
      rcases hcC with rfl|rfl|rfl|rfl
      · by_contra! hh
        have hk2 : k = 2 := by omega
        have hp' : p = 21 := by omega
        exact (by decide : ¬Nat.Prime 21) (hp' ▸ hpp)
      · by_contra! hh
        have hk2 : k = 2 := by omega
        have hp' : p = 33 := by omega
        exact (by decide : ¬Nat.Prime 33) (hp' ▸ hpp)
      · by_contra! hh
        have hk2 : k = 2 := by omega
        have hp' : p = 45 := by omega
        exact (by decide : ¬Nat.Prime 45) (hp' ▸ hpp)
      · by_contra! hh
        have hk2 : k = 2 := by omega
        have hp' : p = 93 := by omega
        exact (by decide : ¬Nat.Prime 93) (hp' ▸ hpp)
    have ht : 2 ≤ 4*c-1 := by have := (hP _ hc).1.two_le; omega
    have hpB := (hb hp).2.trans (B_anti ht hl)
    apply (mul_le_mul_of_nonneg_left hpB (by positivity)).trans
    simp only [B,if_neg hc3,if_pos hcC]
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hcC
    rcases hcC with rfl|rfl|rfl|rfl <;> norm_num
  obtain ⟨L,hL,hleaf,htop⟩ := master_gen hP (prime_dvd_prime_pow Nat.prime_three)
    (by decide) E B (fun p hp => hb hp) (fun p hp c hc hd _ hne => h4 hp hc hd hne)
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hT : T ⊆ P := (Finset.filter_subset _ _).trans hL
  have hw : ∑ q ∈ T, (q+1).factorization 3 ≤ 5 := by
    have hr := budget_kernel3 hP h3 E hT
    have hne : ∏ q ∈ T, (q+1) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by simp)
    rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (mul_ne_zero (by positivity) hne),
      Nat.factorization_mul (by positivity) hne, Finsupp.add_apply,
      Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply] at hr
    by_contra! hlarge
    apply hr
    change 5 + 1 ≤ (2 ^ m + 1).factorization 3 + ∑ i ∈ T, (i+1).factorization 3
    omega
  let D := fun q : ℕ => if q = 11 then (((8/7)/(41/40)) : ℚ) else if q = 17 then ((12/11)/(41/40)^2) else
    if q = 23 then ((16/15)/(41/40)) else if q = 47 then ((32/31)/(41/40)) else 1
  have D1 (q : ℕ) : 1 ≤ D q := by simp only [D]; split_ifs <;> norm_num
  let W : Finset ℕ := {11,17,23,47}
  have hD : ∏ q ∈ T, D q ≤ (((8/7)/(41/40)))*(((12/11)/(41/40)^2))*(((16/15)/(41/40)))*(((32/31)/(41/40))) := by
    have heq : ∏ q ∈ T, D q = ∏ q ∈ T.filter (fun q => q ∈ W), D q := by
      symm
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro q hq hmiss
      have hx : q ∉ W := fun h => hmiss (Finset.mem_filter.mpr ⟨hq,h⟩)
      simp only [W,Finset.mem_insert,Finset.mem_singleton,not_or] at hx
      simp [D,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
    rw [heq]
    have hsub : T.filter (fun q => q ∈ W) ⊆ W := fun q h => (Finset.mem_filter.mp h).2
    have hle := Finset.prod_le_prod_of_subset_of_one_le (f := D) hsub
      (fun q _ => (zero_le_one.trans (D1 q))) (fun q _ _ => D1 q)
    apply hle.trans
    norm_num [W,D,Finset.prod_insert]
  have hwt : ∏ q ∈ T, B q ≤ (41/40 : ℚ)^5*((((8/7)/(41/40)))*(((12/11)/(41/40)^2))*(((16/15)/(41/40)))*(((32/31)/(41/40)))) := by
    calc
      _ ≤ ∏ q ∈ T, ((41/40 : ℚ)^((q+1).factorization 3)*D q) := by
        apply Finset.prod_le_prod
        · intro q hq
          exact (show (0:ℚ) ≤ 1+1/(q:ℚ) by positivity).trans (hb (hT hq)).1
        · intro q hq
          have hd := (Finset.mem_filter.mp hq).2
          have hqP := hT hq
          have h1 := one_le_fact3 (by omega : q+1 ≠ 0) hd
          have hw1 := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 41/40) h1
          by_cases large : 81 ≤ q
          · apply ((hb hqP).2.trans (B_anti (by decide) large)).trans
            exact le_trans (by norm_num : ((81:ℚ)+1)/(81-1) ≤ (41/40)^1*1)
              (mul_le_mul hw1 (D1 q) (by norm_num) (by positivity))
          · have hp := (hP q hqP).1
            have h2 := (hP q hqP).2
            have h5 : q ≠ 5 := fun e => h (e ▸ hqP)
            have hprime (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (d : c ∣ q+1) : c = 3 :=
              Finset.mem_singleton.mp (hleaf q (Finset.mem_filter.mp hq).1 c hc hc2 d)
            have hnf5 : ¬5 ∣ q+1 := fun hd => (by decide : 5 ≠ 3) (hprime 5 (by decide) (by decide) hd)
            have hnf7 : ¬7 ∣ q+1 := fun hd => (by decide : 7 ≠ 3) (hprime 7 (by decide) (by decide) hd)
            have hcase : q=11 ∨ q=17 ∨ q=23 ∨ q=47 ∨ q=53 ∨ q=71 := by
              have : q ≤ 80 := by omega
              interval_cases q <;> first | (norm_num at hp; done) | omega
            rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl
            all_goals first
              | (apply le_trans _ (mul_le_mul_of_nonneg_right hw1 (zero_le_one.trans (D1 _))); norm_num [B,C,D]; done)
              | (apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 41/40) (two_le_fact3 (by decide) (by decide))) (zero_le_one.trans (D1 _))); norm_num [B,C,D]; done)
      _ = (41/40 : ℚ)^(∑ q ∈ T, (q+1).factorization 3) * ∏ q ∈ T, D q := by
        rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by norm_num) hw) hD
        (Finset.prod_nonneg (fun q _ => zero_le_one.trans (D1 q))) (by positivity)
  have hmemb {q} (hq : q ∈ M) := hL (Finset.mem_filter.mp hq).1
  have hmer := mersenne_bound B M (fun q hq => (hP q (hmemb hq)).1)
    (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hd => by
      have he := hleaf q (Finset.mem_filter.mp hq).1 c hc hc2 hd
      have := Finset.mem_singleton.mp he
      subst c
      exact (Finset.mem_filter.mp hq).2 hd))
    (fun q hq => by
      exact ⟨(show (0:ℚ) < 1+1/(q:ℚ) by positivity).trans_le (hb (hmemb hq)).1,(hb (hmemb hq)).2⟩)
    (by norm_num [B,C])
  have hmer' : ∏ q ∈ M, B q ≤ (8388608 / 5803245 : ℚ) := by
    apply hmer.trans
    norm_num [B,C]
  have hs := Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q+1) B
  change (∏ q ∈ T, B q)*(∏ q ∈ M, B q) = _ at hs
  rw [← hs] at htop
  have h2m : (1024 : ℚ) ≤ 2^m := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
  have hbase : 1+1/(2:ℚ)^m ≤ 1+1/1024 := by gcongr
  have hpos : ∀ q ∈ L, 0 ≤ B q := by
    intro q hq
    exact (show (0:ℚ) ≤ 1+1/(q:ℚ) by positivity).trans (hb (hL hq)).1
  have htm := mul_le_mul hwt hmer' (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1)) (by positivity)
  have ha := mul_le_mul (mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ ((1+3^5:ℕ):ℚ) / (3^5:ℕ)))
    htm (mul_nonneg (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1))
      (Finset.prod_nonneg (fun q hq => hpos q (Finset.mem_filter.mp hq).1))) (by positivity)
  have habs := htop.trans ha
  norm_num at habs


-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- The frontier uses explicit divisors for the composite candidates left
after trial division by the first few odd primes. -/
inductive CompositeWitnessTree where
  | empty
  | node (value divisor : ℕ) (lower upper : CompositeWitnessTree)

def CompositeWitnessTree.certifies (v : ℕ) : CompositeWitnessTree → Bool
  | .empty => false
  | .node value d lo hi =>
    if v = value then decide (1 < d ∧ d < v ∧ d ∣ v)
    else if v < value then certifies v lo
    else certifies v hi

private theorem witness_not_prime {v : ℕ} (hp : v.Prime) (table : CompositeWitnessTree) :
    CompositeWitnessTree.certifies v table = false := by
  induction table with
  | empty => rfl
  | node value d lo hi hlo hhi =>
    by_cases he : v = value
    · have hbad : ¬ (1 < d ∧ d < v ∧ d ∣ v) := by
        rintro ⟨hd1, hdv, hdiv⟩
        rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega
      simp only [CompositeWitnessTree.certifies, if_pos he]
      simp [hbad]
    · by_cases hl : v < value
      · simpa [CompositeWitnessTree.certifies, he, hl] using hlo
      · simpa [CompositeWitnessTree.certifies, he, hl] using hhi

private def compositeTree0 : CompositeWitnessTree :=
  (.node 10921 67
    (.node 8083 59
    (.node 3551 53
    (.node 3481 59
    .empty
    .empty)
    .empty)
    (.node 9727 71
    (.node 8383 83
    .empty
    .empty)
    .empty))
    (.node 13303 53
    (.node 12191 73
    (.node 12031 53
    .empty
    .empty)
    .empty)
    (.node 16147 67
    .empty
    .empty)))

private def compositeTree1 : CompositeWitnessTree :=
  (.node 26023 53
    (.node 19303 97
    (.node 17617 79
    (.node 17287 59
    .empty
    .empty)
    .empty)
    (.node 24511 127
    (.node 19321 139
    .empty
    .empty)
    .empty))
    (.node 26857 107
    (.node 26623 79
    (.node 26311 83
    .empty
    .empty)
    .empty)
    (.node 32761 181
    .empty
    .empty)))

private def compositeTree2 : CompositeWitnessTree :=
  (.node 48703 113
    (.node 39547 71
    (.node 38911 167
    (.node 33043 173
    .empty
    .empty)
    .empty)
    (.node 47167 101
    (.node 47071 103
    .empty
    .empty)
    .empty))
    (.node 54463 107
    (.node 51943 127
    (.node 50887 151
    .empty
    .empty)
    .empty)
    (.node 55567 181
    .empty
    .empty)))

private def compositeTree3 : CompositeWitnessTree :=
  (.node 78943 89
    (.node 72511 59
    (.node 64723 59
    (.node 64261 179
    .empty
    .empty)
    .empty)
    (.node 75043 101
    .empty
    .empty))
    (.node 96127 97
    (.node 91451 109
    (.node 88063 83
    .empty
    .empty)
    .empty)
    (.node 98291 227
    .empty
    .empty)))

private def compositeTree4 : CompositeWitnessTree :=
  (.node 105463 263
    (.node 101791 137
    (.node 101767 149
    (.node 100423 233
    .empty
    .empty)
    .empty)
    (.node 104647 227
    (.node 104641 269
    .empty
    .empty)
    .empty))
    (.node 107431 53
    (.node 107017 103
    (.node 105631 73
    .empty
    .empty)
    .empty)
    (.node 108853 199
    .empty
    .empty)))

private def compositeTree5 : CompositeWitnessTree :=
  (.node 129343 211
    (.node 113653 89
    (.node 113401 151
    (.node 109783 311
    .empty
    .empty)
    .empty)
    (.node 123103 257
    (.node 121801 349
    .empty
    .empty)
    .empty))
    (.node 138367 179
    (.node 136141 109
    (.node 132841 71
    .empty
    .empty)
    .empty)
    (.node 140927 53
    .empty
    .empty)))

private def compositeTree6 : CompositeWitnessTree :=
  (.node 152587 53
    (.node 150361 53
    (.node 146431 127
    (.node 146371 197
    .empty
    .empty)
    .empty)
    (.node 151891 193
    (.node 150817 67
    .empty
    .empty)
    .empty))
    (.node 154177 53
    (.node 152731 163
    (.node 152687 179
    .empty
    .empty)
    .empty)
    (.node 155647 317
    .empty
    .empty)))

private def compositeTree7 : CompositeWitnessTree :=
  (.node 186943 71
    (.node 180223 229
    (.node 163201 293
    (.node 158203 281
    .empty
    .empty)
    .empty)
    (.node 182557 311
    .empty
    .empty))
    (.node 195583 131
    (.node 195067 97
    (.node 194563 53
    .empty
    .empty)
    .empty)
    (.node 195847 151
    .empty
    .empty)))

private def compositeTree8 : CompositeWitnessTree :=
  (.node 225551 283
    (.node 209113 79
    (.node 205567 199
    (.node 196607 421
    .empty
    .empty)
    .empty)
    (.node 215071 449
    (.node 214327 79
    .empty
    .empty)
    .empty))
    (.node 242917 421
    (.node 227327 59
    (.node 227287 167
    .empty
    .empty)
    .empty)
    (.node 264191 61
    .empty
    .empty)))

private def compositeTree9 : CompositeWitnessTree :=
  (.node 304783 67
    (.node 292651 311
    (.node 286207 503
    (.node 276547 97
    .empty
    .empty)
    .empty)
    (.node 296671 241
    (.node 292687 487
    .empty
    .empty)
    .empty))
    (.node 305467 251
    (.node 305317 211
    (.node 304921 73
    .empty
    .empty)
    .empty)
    (.node 308863 73
    .empty
    .empty)))

private def compositeTree10 : CompositeWitnessTree :=
  (.node 350611 67
    (.node 315901 103
    (.node 315871 73
    (.node 312877 59
    .empty
    .empty)
    .empty)
    (.node 334003 569
    (.node 320197 97
    .empty
    .empty)
    .empty))
    (.node 380467 101
    (.node 380143 97
    (.node 360403 383
    .empty
    .empty)
    .empty)
    (.node 383881 103
    .empty
    .empty)))

private def compositeTree11 : CompositeWitnessTree :=
  (.node 415033 181
    (.node 401767 383
    (.node 392191 173
    (.node 391927 349
    .empty
    .empty)
    .empty)
    (.node 407467 277
    .empty
    .empty))
    (.node 424321 211
    (.node 418567 89
    (.node 417607 179
    .empty
    .empty)
    .empty)
    (.node 427543 229
    .empty
    .empty)))

private def compositeTree12 : CompositeWitnessTree :=
  (.node 516601 359
    (.node 451091 317
    (.node 450733 167
    (.node 437911 149
    .empty
    .empty)
    .empty)
    (.node 492493 587
    (.node 454591 83
    .empty
    .empty)
    .empty))
    (.node 526333 107
    (.node 525271 61
    (.node 520441 653
    .empty
    .empty)
    .empty)
    (.node 526663 283
    .empty
    .empty)))

private def compositeTree13 : CompositeWitnessTree :=
  (.node 610663 313
    (.node 566221 137
    (.node 560011 103
    (.node 544573 227
    .empty
    .empty)
    .empty)
    (.node 585631 271
    (.node 580897 151
    .empty
    .empty)
    .empty))
    (.node 611563 283
    (.node 610927 179
    (.node 610751 149
    .empty
    .empty)
    .empty)
    (.node 616711 149
    .empty
    .empty)))

private def compositeTree14 : CompositeWitnessTree :=
  (.node 651787 269
    (.node 632767 53
    (.node 627883 131
    (.node 627863 139
    .empty
    .empty)
    .empty)
    (.node 636583 53
    (.node 632783 191
    .empty
    .empty)
    .empty))
    (.node 731701 409
    (.node 730231 61
    (.node 652807 107
    .empty
    .empty)
    .empty)
    (.node 731707 67
    .empty
    .empty)))

private def compositeTree15 : CompositeWitnessTree :=
  (.node 822271 89
    (.node 808141 229
    (.node 760663 107
    (.node 757573 131
    .empty
    .empty)
    .empty)
    (.node 814441 71
    .empty
    .empty))
    (.node 836167 71
    (.node 835231 523
    (.node 826261 79
    .empty
    .empty)
    .empty)
    (.node 845023 83
    .empty
    .empty)))

private def compositeTree16 : CompositeWitnessTree :=
  (.node 196093 157
    (.node 98303 197
    (.node 33017 137
    (.node 16543 71
    compositeTree0
    compositeTree1)
    (.node 56387 113
    compositeTree2
    compositeTree3))
    (.node 141727 239
    (.node 109477 83
    compositeTree4
    compositeTree5)
    (.node 158173 61
    compositeTree6
    compositeTree7)))
    (.node 433933 293
    (.node 309151 173
    (.node 264703 151
    compositeTree8
    compositeTree9)
    (.node 389821 457
    compositeTree10
    compositeTree11))
    (.node 617821 53
    (.node 544567 131
    compositeTree12
    compositeTree13)
    (.node 744241 751
    compositeTree14
    compositeTree15))))

private def compositeTree17 : CompositeWitnessTree :=
  (.node 902107 419
    (.node 860191 787
    (.node 859063 61
    (.node 850327 199
    .empty
    .empty)
    .empty)
    (.node 869047 379
    (.node 868981 181
    .empty
    .empty)
    .empty))
    (.node 909163 181
    (.node 907261 149
    (.node 907201 53
    .empty
    .empty)
    .empty)
    (.node 971623 401
    .empty
    .empty)))

private def compositeTree18 : CompositeWitnessTree :=
  (.node 1048511 487
    (.node 975607 311
    (.node 975487 127
    (.node 971743 881
    .empty
    .empty)
    .empty)
    (.node 1035583 137
    (.node 999121 191
    .empty
    .empty)
    .empty))
    (.node 1056767 53
    (.node 1056751 563
    (.node 1052383 59
    .empty
    .empty)
    .empty)
    (.node 1105471 151
    .empty
    .empty)))

private def compositeTree19 : CompositeWitnessTree :=
  (.node 1171327 59
    (.node 1127551 71
    (.node 1123753 199
    (.node 1106431 241
    .empty
    .empty)
    .empty)
    (.node 1160191 569
    (.node 1133617 53
    .empty
    .empty)
    .empty))
    (.node 1195903 331
    (.node 1194217 167
    (.node 1186687 523
    .empty
    .empty)
    .empty)
    (.node 1202911 211
    .empty
    .empty)))

private def compositeTree20 : CompositeWitnessTree :=
  (.node 1236607 71
    (.node 1221887 683
    (.node 1221343 67
    (.node 1221271 71
    .empty
    .empty)
    .empty)
    (.node 1223503 83
    .empty
    .empty))
    (.node 1253743 89
    (.node 1252981 163
    (.node 1243063 89
    .empty
    .empty)
    .empty)
    (.node 1265567 61
    .empty
    .empty)))

private def compositeTree21 : CompositeWitnessTree :=
  (.node 1509103 347
    (.node 1398013 173
    (.node 1336147 1013
    (.node 1310983 181
    .empty
    .empty)
    .empty)
    (.node 1501183 1103
    (.node 1491487 67
    .empty
    .empty)
    .empty))
    (.node 1559287 113
    (.node 1540093 271
    (.node 1539907 167
    .empty
    .empty)
    .empty)
    (.node 1566973 373
    .empty
    .empty)))

private def compositeTree22 : CompositeWitnessTree :=
  (.node 1703623 509
    (.node 1674367 547
    (.node 1628287 211
    (.node 1572863 71
    .empty
    .empty)
    .empty)
    (.node 1700701 89
    (.node 1690111 701
    .empty
    .empty)
    .empty))
    (.node 1800031 59
    (.node 1738111 317
    (.node 1710481 113
    .empty
    .empty)
    .empty)
    (.node 1804111 311
    .empty
    .empty)))

private def compositeTree23 : CompositeWitnessTree :=
  (.node 1818493 151
    (.node 1809151 71
    (.node 1804367 241
    (.node 1804343 1109
    .empty
    .empty)
    .empty)
    (.node 1818463 167
    (.node 1818301 541
    .empty
    .empty)
    .empty))
    (.node 1948831 257
    (.node 1928263 97
    (.node 1924717 293
    .empty
    .empty)
    .empty)
    (.node 1950847 127
    .empty
    .empty)))

private def compositeTree24 : CompositeWitnessTree :=
  (.node 2017207 797
    (.node 1969951 59
    (.node 1969663 379
    (.node 1965857 353
    .empty
    .empty)
    .empty)
    (.node 1970047 139
    .empty
    .empty))
    (.node 2104831 829
    (.node 2096767 233
    (.node 2080513 71
    .empty
    .empty)
    .empty)
    (.node 2108023 827
    .empty
    .empty)))

private def compositeTree25 : CompositeWitnessTree :=
  (.node 2323771 109
    (.node 2264887 179
    (.node 2240383 881
    (.node 2115583 197
    .empty
    .empty)
    .empty)
    (.node 2289631 839
    (.node 2289241 337
    .empty
    .empty)
    .empty))
    (.node 2443603 59
    (.node 2442751 97
    (.node 2405503 97
    .empty
    .empty)
    .empty)
    (.node 2443711 167
    .empty
    .empty)))

private def compositeTree26 : CompositeWitnessTree :=
  (.node 2607463 577
    (.node 2546023 89
    (.node 2531327 67
    (.node 2531071 89
    .empty
    .empty)
    .empty)
    (.node 2607151 59
    (.node 2549221 883
    .empty
    .empty)
    .empty))
    (.node 2786263 53
    (.node 2647423 467
    (.node 2621623 227
    .empty
    .empty)
    .empty)
    (.node 2883583 743
    .empty
    .empty)))

private def compositeTree27 : CompositeWitnessTree :=
  (.node 3046867 97
    (.node 3006463 59
    (.node 2949607 811
    (.node 2926463 241
    .empty
    .empty)
    .empty)
    (.node 3029693 859
    (.node 3014623 641
    .empty
    .empty)
    .empty))
    (.node 3133693 79
    (.node 3133687 577
    (.node 3121147 937
    .empty
    .empty)
    .empty)
    (.node 3133951 379
    .empty
    .empty)))

private def compositeTree28 : CompositeWitnessTree :=
  (.node 3346423 1733
    (.node 3231133 271
    (.node 3213823 131
    (.node 3145343 61
    .empty
    .empty)
    .empty)
    (.node 3257767 523
    .empty
    .empty))
    (.node 3400853 67
    (.node 3400783 503
    (.node 3348607 709
    .empty
    .empty)
    .empty)
    (.node 3401407 311
    .empty
    .empty)))

private def compositeTree29 : CompositeWitnessTree :=
  (.node 3513343 281
    (.node 3476191 1129
    (.node 3440587 1607
    (.node 3429247 137
    .empty
    .empty)
    .empty)
    (.node 3485893 401
    (.node 3485707 1619
    .empty
    .empty)
    .empty))
    (.node 3628831 131
    (.node 3608831 101
    (.node 3608687 67
    .empty
    .empty)
    .empty)
    (.node 3636433 97
    .empty
    .empty)))

private def compositeTree30 : CompositeWitnessTree :=
  (.node 4039201 139
    (.node 3932177 1733
    (.node 3871561 97
    (.node 3871213 1303
    .empty
    .empty)
    .empty)
    (.node 4034431 367
    (.node 3939967 53
    .empty
    .empty)
    .empty))
    (.node 4194031 79
    (.node 4160773 113
    (.node 4039933 509
    .empty
    .empty)
    .empty)
    (.node 4210903 53
    .empty
    .empty)))

private def compositeTree31 : CompositeWitnessTree :=
  (.node 4403863 443
    (.node 4388863 223
    (.node 4227071 829
    (.node 4227007 1657
    .empty
    .empty)
    .empty)
    (.node 4391143 509
    (.node 4390783 83
    .empty
    .empty)
    .empty))
    (.node 4535287 1091
    (.node 4509247 269
    (.node 4409863 257
    .empty
    .empty)
    .empty)
    (.node 4575223 89
    .empty
    .empty)))

private def compositeTree32 : CompositeWitnessTree :=
  (.node 4847837 307
    (.node 4685311 337
    (.node 4648453 587
    (.node 4640767 2069
    .empty
    .empty)
    .empty)
    (.node 4783543 59
    .empty
    .empty))
    (.node 4885087 73
    (.node 4878751 877
    (.node 4848593 239
    .empty
    .empty)
    .empty)
    (.node 4885471 101
    .empty
    .empty)))

private def compositeTree33 : CompositeWitnessTree :=
  (.node 2113277 73
    (.node 1303583 89
    (.node 1106191 59
    (.node 971647 229
    compositeTree17
    compositeTree18)
    (.node 1207711 53
    compositeTree19
    compositeTree20))
    (.node 1804223 521
    (.node 1572541 89
    compositeTree21
    compositeTree22)
    (.node 1950967 479
    compositeTree23
    compositeTree24)))
    (.node 3413551 797
    (.node 2903981 67
    (.node 2505211 199
    compositeTree25
    compositeTree26)
    (.node 3145213 761
    compositeTree27
    compositeTree28))
    (.node 4226941 83
    (.node 3637247 61
    compositeTree29
    compositeTree30)
    (.node 4640743 983
    compositeTree31
    compositeTree32))))

private def compositeTree34 : CompositeWitnessTree :=
  (.node 4949767 457
    (.node 4903621 167
    (.node 4887403 563
    (.node 4887121 1973
    .empty
    .empty)
    .empty)
    (.node 4946911 151
    (.node 4941823 439
    .empty
    .empty)
    .empty))
    (.node 5062271 167
    (.node 5023103 929
    (.node 4980697 1747
    .empty
    .empty)
    .empty)
    (.node 5062627 1847
    .empty
    .empty)))

private def compositeTree35 : CompositeWitnessTree :=
  (.node 5572381 811
    (.node 5222983 271
    (.node 5220967 103
    (.node 5213743 71
    .empty
    .empty)
    .empty)
    (.node 5335423 79
    (.node 5293471 491
    .empty
    .empty)
    .empty))
    (.node 5852543 751
    (.node 5767123 61
    (.node 5593813 1423
    .empty
    .empty)
    .empty)
    (.node 5853103 2053
    .empty
    .empty)))

private def compositeTree36 : CompositeWitnessTree :=
  (.node 6238207 107
    (.node 6093823 79
    (.node 6059387 89
    (.node 6029311 103
    .empty
    .empty)
    .empty)
    (.node 6237151 313
    (.node 6159631 1607
    .empty
    .empty)
    .empty))
    (.node 6290287 1019
    (.node 6242303 73
    (.node 6241541 829
    .empty
    .empty)
    .empty)
    (.node 6291407 1873
    .empty
    .empty)))

private def compositeTree37 : CompositeWitnessTree :=
  (.node 6760063 191
    (.node 6513151 257
    (.node 6464791 389
    (.node 6463783 353
    .empty
    .empty)
    .empty)
    (.node 6662143 71
    .empty
    .empty))
    (.node 6823087 313
    (.node 6814903 953
    (.node 6801481 1867
    .empty
    .empty)
    .empty)
    (.node 6827773 157
    .empty
    .empty)))

private def compositeTree38 : CompositeWitnessTree :=
  (.node 7216393 1367
    (.node 6950767 61
    (.node 6942973 109
    (.node 6875647 181
    .empty
    .empty)
    .empty)
    (.node 7111231 523
    (.node 6952447 73
    .empty
    .empty)
    .empty))
    (.node 7217647 59
    (.node 7217471 107
    (.node 7216511 71
    .empty
    .empty)
    .empty)
    (.node 7255543 73
    .empty
    .empty)))

private def compositeTree39 : CompositeWitnessTree :=
  (.node 7773151 71
    (.node 7273207 83
    (.node 7257631 2371
    (.node 7256761 641
    .empty
    .empty)
    .empty)
    (.node 7710697 1069
    (.node 7273471 113
    .empty
    .empty)
    .empty))
    (.node 7879903 1307
    (.node 7795327 373
    (.node 7773823 673
    .empty
    .empty)
    .empty)
    (.node 7880701 283
    .empty
    .empty)))

private def compositeTree40 : CompositeWitnessTree :=
  (.node 8452607 173
    (.node 8387551 137
    (.node 8015263 107
    (.node 7960663 227
    .empty
    .empty)
    .empty)
    (.node 8391821 257
    (.node 8387923 683
    .empty
    .empty)
    .empty))
    (.node 8837767 97
    (.node 8782303 1663
    (.node 8781823 1973
    .empty
    .empty)
    .empty)
    (.node 8851327 313
    .empty
    .empty)))

private def compositeTree41 : CompositeWitnessTree :=
  (.node 9156991 647
    (.node 9019391 227
    (.node 9017923 71
    (.node 8948903 101
    .empty
    .empty)
    .empty)
    (.node 9069901 89
    .empty
    .empty))
    (.node 9295261 631
    (.node 9295087 53
    (.node 9213901 163
    .empty
    .empty)
    .empty)
    (.node 9492487 71
    .empty
    .empty)))

private def compositeTree42 : CompositeWitnessTree :=
  (.node 9765127 71
    (.node 9676231 151
    (.node 9604603 179
    (.node 9601453 1279
    .empty
    .empty)
    .empty)
    (.node 9757567 199
    (.node 9697703 653
    .empty
    .empty)
    .empty))
    (.node 9773383 449
    (.node 9773327 79
    (.node 9772031 457
    .empty
    .empty)
    .empty)
    (.node 9773677 53
    .empty
    .empty)))

private def compositeTree43 : CompositeWitnessTree :=
  (.node 10427203 401
    (.node 9894727 181
    (.node 9818623 157
    (.node 9797527 53
    .empty
    .empty)
    .empty)
    (.node 10184407 619
    (.node 9959647 1747
    .empty
    .empty)
    .empty))
    (.node 10725151 1423
    (.node 10444087 97
    (.node 10428073 59
    .empty
    .empty)
    .empty)
    (.node 11532883 479
    .empty
    .empty)))

private def compositeTree44 : CompositeWitnessTree :=
  (.node 11907901 127
    (.node 11707291 1019
    (.node 11705783 113
    (.node 11705087 97
    .empty
    .empty)
    .empty)
    (.node 11800231 73
    (.node 11707327 89
    .empty
    .empty)
    .empty))
    (.node 12025121 113
    (.node 12023653 251
    (.node 11930887 179
    .empty
    .empty)
    .empty)
    (.node 12057151 769
    .empty
    .empty)))

private def compositeTree45 : CompositeWitnessTree :=
  (.node 12481813 557
    (.node 12119801 2551
    (.node 12072097 313
    (.node 12069373 1721
    .empty
    .empty)
    .empty)
    (.node 12187471 83
    .empty
    .empty))
    (.node 12548611 71
    (.node 12534751 113
    (.node 12534733 449
    .empty
    .empty)
    .empty)
    (.node 12581311 61
    .empty
    .empty)))

private def compositeTree46 : CompositeWitnessTree :=
  (.node 13631461 557
    (.node 13328383 653
    (.node 12930271 73
    (.node 12927583 67
    .empty
    .empty)
    .empty)
    (.node 13575607 67
    (.node 13497943 101
    .empty
    .empty)
    .empty))
    (.node 13762351 53
    (.node 13745023 173
    (.node 13716991 151
    .empty
    .empty)
    .empty)
    (.node 13794061 1061
    .empty
    .empty)))

private def compositeTree47 : CompositeWitnessTree :=
  (.node 14297341 71
    (.node 13942633 67
    (.node 13904767 61
    (.node 13903711 359
    .empty
    .empty)
    .empty)
    (.node 14222371 73
    (.node 13943581 229
    .empty
    .empty)
    .empty))
    (.node 14514341 293
    (.node 14511103 97
    (.node 14396203 1447
    .empty
    .empty)
    .empty)
    (.node 14515327 1931
    .empty
    .empty)))

private def compositeTree48 : CompositeWitnessTree :=
  (.node 16156807 2389
    (.node 15759871 541
    (.node 15758521 71
    (.node 15545983 83
    .empty
    .empty)
    .empty)
    (.node 16137727 1889
    (.node 15985951 1249
    .empty
    .empty)
    .empty))
    (.node 16646143 113
    (.node 16202623 337
    (.node 16200823 983
    .empty
    .empty)
    .empty)
    (.node 16775071 1447
    .empty
    .empty)))

private def compositeTree49 : CompositeWitnessTree :=
  (.node 17702647 1553
    (.node 16817167 317
    (.node 16777087 71
    (.node 16776103 191
    .empty
    .empty)
    .empty)
    (.node 16904191 53
    .empty
    .empty))
    (.node 17727487 457
    (.node 17727103 937
    (.node 17702911 127
    .empty
    .empty)
    .empty)
    (.node 17897783 107
    .empty
    .empty)))

private def compositeTree50 : CompositeWitnessTree :=
  (.node 9566503 541
    (.node 6857761 347
    (.node 6028207 59
    (.node 5092201 67
    compositeTree34
    compositeTree35)
    (.node 6428287 97
    compositeTree36
    compositeTree37))
    (.node 7900621 113
    (.node 7256323 229
    compositeTree38
    compositeTree39)
    (.node 8863741 881
    compositeTree40
    compositeTree41)))
    (.node 12927073 109
    (.node 11614403 1571
    (.node 9797503 71
    compositeTree42
    compositeTree43)
    (.node 12069247 1109
    compositeTree44
    compositeTree45))
    (.node 14546173 1523
    (.node 13832383 1451
    compositeTree46
    compositeTree47)
    (.node 16775167 1531
    compositeTree48
    compositeTree49))))

private def compositeTree51 : CompositeWitnessTree :=
  (.node 18732211 3581
    (.node 18037247 97
    (.node 18036973 4241
    (.node 18036223 139
    .empty
    .empty)
    .empty)
    (.node 18722887 1693
    (.node 18590527 157
    .empty
    .empty)
    .empty))
    (.node 19246321 1571
    (.node 19202173 1667
    (.node 18735103 2617
    .empty
    .empty)
    .empty)
    (.node 19246333 1259
    .empty
    .empty)))

private def compositeTree52 : CompositeWitnessTree :=
  (.node 19541887 2357
    (.node 19396963 61
    (.node 19395407 2683
    (.node 19304287 761
    .empty
    .empty)
    .empty)
    (.node 19541503 3203
    (.node 19540351 373
    .empty
    .empty)
    .empty))
    (.node 19546607 3847
    (.node 19546507 1733
    (.node 19544047 79
    .empty
    .empty)
    .empty)
    (.node 19546777 683
    .empty
    .empty)))

private def compositeTree53 : CompositeWitnessTree :=
  (.node 20217853 67
    (.node 20047711 61
    (.node 19799047 181
    (.node 19787623 139
    .empty
    .empty)
    .empty)
    (.node 20091583 1609
    (.node 20090383 113
    .empty
    .empty)
    .empty))
    (.node 20250623 79
    (.node 20248573 107
    (.node 20219977 53
    .empty
    .empty)
    .empty)
    (.node 20368807 79
    .empty
    .empty)))

private def compositeTree54 : CompositeWitnessTree :=
  (.node 21173821 127
    (.node 20888191 4283
    (.node 20883601 557
    (.node 20720443 107
    .empty
    .empty)
    .empty)
    (.node 20890921 73
    .empty
    .empty))
    (.node 21375421 563
    (.node 21369727 2551
    (.node 21173863 163
    .empty
    .empty)
    .empty)
    (.node 21450271 83
    .empty
    .empty)))

private def compositeTree55 : CompositeWitnessTree :=
  (.node 24341503 131
    (.node 23414527 101
    (.node 23068627 149
    (.node 22378183 1013
    .empty
    .empty)
    .empty)
    (.node 24112831 67
    (.node 23414591 239
    .empty
    .empty)
    .empty))
    (.node 24608767 89
    (.node 24568447 79
    (.node 24416383 59
    .empty
    .empty)
    .empty)
    (.node 24948733 941
    .empty
    .empty)))

private def compositeTree56 : CompositeWitnessTree :=
  (.node 25162751 787
    (.node 25161151 2027
    (.node 25160671 2531
    (.node 25069567 1307
    .empty
    .empty)
    .empty)
    (.node 25162727 113
    (.node 25162723 227
    .empty
    .empty)
    .empty))
    (.node 26058751 181
    (.node 25713151 83
    (.node 25165631 233
    .empty
    .empty)
    .empty)
    (.node 26076097 61
    .empty
    .empty)))

private def compositeTree57 : CompositeWitnessTree :=
  (.node 27259543 53
    (.node 27000703 157
    (.node 26968063 643
    (.node 26557477 241
    .empty
    .empty)
    .empty)
    (.node 27211727 1621
    (.node 27152407 353
    .empty
    .empty)
    .empty))
    (.node 27431647 137
    (.node 27262897 59
    (.node 27259621 4007
    .empty
    .empty)
    .empty)
    (.node 27526207 79
    .empty
    .empty)))

private def compositeTree58 : CompositeWitnessTree :=
  (.node 28103743 2111
    (.node 27809791 191
    (.node 27666607 1163
    (.node 27592273 1171
    .empty
    .empty)
    .empty)
    (.node 27885271 257
    .empty
    .empty))
    (.node 28869887 269
    (.node 28867583 3391
    (.node 28444903 59
    .empty
    .empty)
    .empty)
    (.node 28870507 61
    .empty
    .empty)))

private def compositeTree59 : CompositeWitnessTree :=
  (.node 30974623 2887
    (.node 30797791 97
    (.node 29097983 877
    (.node 28946431 1129
    .empty
    .empty)
    .empty)
    (.node 30972511 53
    (.node 30970657 2801
    .empty
    .empty)
    .empty))
    (.node 31215607 349
    (.node 31096831 5087
    (.node 31092223 1307
    .empty
    .empty)
    .empty)
    (.node 31219711 107
    .empty
    .empty)))

private def compositeTree60 : CompositeWitnessTree :=
  (.node 33062023 877
    (.node 31522807 101
    (.node 31519231 467
    (.node 31457423 131
    .empty
    .empty)
    .empty)
    (.node 32269591 103
    (.node 32060983 251
    .empty
    .empty)
    .empty))
    (.node 33546263 3803
    (.node 33304861 127
    (.node 33288223 887
    .empty
    .empty)
    .empty)
    (.node 33550207 761
    .empty
    .empty)))

private def compositeTree61 : CompositeWitnessTree :=
  (.node 33816317 257
    (.node 33677311 191
    (.node 33562883 4567
    (.node 33552383 643
    .empty
    .empty)
    .empty)
    (.node 33812447 5261
    (.node 33810383 109
    .empty
    .empty)
    .empty))
    (.node 35840767 787
    (.node 35450647 953
    (.node 35405311 617
    .empty
    .empty)
    .empty)
    (.node 35955223 2251
    .empty
    .empty)))

private def compositeTree62 : CompositeWitnessTree :=
  (.node 37187377 1823
    (.node 36634111 439
    (.node 36627967 59
    (.node 36627901 3259
    .empty
    .empty)
    .empty)
    (.node 37181047 67
    .empty
    .empty))
    (.node 37969951 257
    (.node 37480447 379
    (.node 37465633 5693
    .empty
    .empty)
    .empty)
    (.node 37971943 173
    .empty
    .empty)))

private def compositeTree63 : CompositeWitnessTree :=
  (.node 38704927 61
    (.node 38492647 61
    (.node 38488063 257
    (.node 38470051 73
    .empty
    .empty)
    .empty)
    (.node 38608567 181
    (.node 38494207 211
    .empty
    .empty)
    .empty))
    (.node 38797237 73
    (.node 38792353 151
    (.node 38705287 1381
    .empty
    .empty)
    .empty)
    (.node 39088121 269
    .empty
    .empty)))

private def compositeTree64 : CompositeWitnessTree :=
  (.node 40414393 193
    (.node 39534883 131
    (.node 39099391 67
    (.node 39094711 593
    .empty
    .empty)
    .empty)
    (.node 40083391 557
    .empty
    .empty))
    (.node 40440247 2633
    (.node 40435711 97
    (.node 40428307 599
    .empty
    .empty)
    .empty)
    (.node 40496297 1913
    .empty
    .empty)))

private def compositeTree65 : CompositeWitnessTree :=
  (.node 41779831 3529
    (.node 40737943 67
    (.node 40501247 2963
    (.node 40500727 59
    .empty
    .empty)
    .empty)
    (.node 41714303 937
    (.node 40787941 101
    .empty
    .empty)
    .empty))
    (.node 42739447 857
    (.node 42405553 61
    (.node 42346963 251
    .empty
    .empty)
    .empty)
    (.node 44736511 2731
    .empty
    .empty)))

private def compositeTree66 : CompositeWitnessTree :=
  (.node 46829567 367
    (.node 46725001 199
    (.node 46360333 4297
    (.node 46131703 1867
    .empty
    .empty)
    .empty)
    (.node 46829183 337
    .empty
    .empty))
    (.node 47825143 2213
    (.node 47641591 113
    (.node 47200927 607
    .empty
    .empty)
    .empty)
    (.node 48103423 71
    .empty
    .empty)))

private def compositeTree67 : CompositeWitnessTree :=
  (.node 28870591 103
    (.node 22075783 2543
    (.node 19549951 53
    (.node 19254127 2099
    compositeTree51
    compositeTree52)
    (.node 20369023 137
    compositeTree53
    compositeTree54))
    (.node 26309887 347
    (.node 25068541 89
    compositeTree55
    compositeTree56)
    (.node 27578833 3571
    compositeTree57
    compositeTree58)))
    (.node 38403613 157
    (.node 33552223 569
    (.node 31457417 409
    compositeTree59
    compositeTree60)
    (.node 36231751 5927
    compositeTree61
    compositeTree62))
    (.node 40500223 239
    (.node 39094567 67
    compositeTree63
    compositeTree64)
    (.node 45088423 1213
    compositeTree65
    compositeTree66))))

private def compositeTree68 : CompositeWitnessTree :=
  (.node 49283071 3659
    (.node 48288391 2069
    (.node 48234127 6451
    (.node 48195841 73
    .empty
    .empty)
    .empty)
    (.node 48472351 173
    (.node 48470423 83
    .empty
    .empty)
    .empty))
    (.node 50139007 53
    (.node 49897213 1499
    (.node 49808383 83
    .empty
    .empty)
    .empty)
    (.node 50143231 233
    .empty
    .empty)))

private def compositeTree69 : CompositeWitnessTree :=
  (.node 50331251 2707
    (.node 50323453 197
    (.node 50323423 4099
    (.node 50321407 2213
    .empty
    .empty)
    .empty)
    (.node 50325503 1201
    (.node 50325427 61
    .empty
    .empty)
    .empty))
    (.node 50331583 1289
    (.node 50331503 53
    (.node 50331263 97
    .empty
    .empty)
    .empty)
    (.node 50331647 6563
    .empty
    .empty)))

private def compositeTree70 : CompositeWitnessTree :=
  (.node 53576671 71
    (.node 53114917 1283
    (.node 52124287 359
    (.node 52114423 53
    .empty
    .empty)
    .empty)
    (.node 53533021 53
    (.node 53514751 61
    .empty
    .empty)
    .empty))
    (.node 53844481 1123
    (.node 53579521 443
    (.node 53576701 3389
    .empty
    .empty)
    .empty)
    (.node 54419251 997
    .empty
    .empty)))

private def compositeTree71 : CompositeWitnessTree :=
  (.node 55179181 1753
    (.node 54547621 1487
    (.node 54423547 59
    (.node 54423293 149
    .empty
    .empty)
    .empty)
    (.node 55157671 4993
    .empty
    .empty))
    (.node 56213503 1867
    (.node 55614847 241
    (.node 55326223 53
    .empty
    .empty)
    .empty)
    (.node 56463853 109
    .empty
    .empty)))

private def compositeTree72 : CompositeWitnessTree :=
  (.node 58062331 829
    (.node 57739007 2671
    (.node 57608723 83
    (.node 56889823 863
    .empty
    .empty)
    .empty)
    (.node 58060927 67
    (.node 57739771 239
    .empty
    .empty)
    .empty))
    (.node 58191871 383
    (.node 58188863 4289
    (.node 58185727 5233
    .empty
    .empty)
    .empty)
    (.node 58195967 197
    .empty
    .empty)))

private def compositeTree73 : CompositeWitnessTree :=
  (.node 62430847 1567
    (.node 62185471 241
    (.node 61704421 1447
    (.node 61595647 233
    .empty
    .empty)
    .empty)
    (.node 62193247 593
    (.node 62187007 109
    .empty
    .empty)
    .empty))
    (.node 62438911 229
    (.node 62434663 179
    (.node 62431231 101
    .empty
    .empty)
    .empty)
    (.node 62920867 3011
    .empty
    .empty)))

private def compositeTree74 : CompositeWitnessTree :=
  (.node 67092527 67
    (.node 66576193 61
    (.node 64638943 3517
    (.node 64550911 113
    .empty
    .empty)
    .empty)
    (.node 67092503 1279
    (.node 66609001 229
    .empty
    .empty)
    .empty))
    (.node 67104727 71
    (.node 67104671 1187
    (.node 67096573 397
    .empty
    .empty)
    .empty)
    (.node 67104761 5939
    .empty
    .empty)))

private def compositeTree75 : CompositeWitnessTree :=
  (.node 67632127 2843
    (.node 67620863 461
    (.node 67125767 5399
    (.node 67125763 73
    .empty
    .empty)
    .empty)
    (.node 67624891 6199
    .empty
    .empty))
    (.node 70796287 53
    (.node 70258303 751
    (.node 70252543 2609
    .empty
    .empty)
    .empty)
    (.node 70803001 887
    .empty
    .empty)))

private def compositeTree76 : CompositeWitnessTree :=
  (.node 72476671 103
    (.node 72148991 307
    (.node 72146323 647
    (.node 71591423 2803
    .empty
    .empty)
    .empty)
    (.node 72476407 139
    (.node 72163327 599
    .empty
    .empty)
    .empty))
    (.node 73610791 73
    (.node 72559231 71
    (.node 72551551 229
    .empty
    .empty)
    .empty)
    (.node 74252287 151
    .empty
    .empty)))

private def compositeTree77 : CompositeWitnessTree :=
  (.node 74960383 3361
    (.node 74841847 83
    (.node 74375263 8263
    (.node 74362111 61
    .empty
    .empty)
    .empty)
    (.node 74850361 137
    (.node 74842111 101
    .empty
    .empty)
    .empty))
    (.node 76545463 4987
    (.node 75943927 439
    (.node 74964991 113
    .empty
    .empty)
    .empty)
    (.node 76545901 97
    .empty
    .empty)))

private def compositeTree78 : CompositeWitnessTree :=
  (.node 77621503 4253
    (.node 77416447 5381
    (.node 77016487 3137
    (.node 76986367 163
    .empty
    .empty)
    .empty)
    (.node 77594623 61
    (.node 77480503 2399
    .empty
    .empty)
    .empty))
    (.node 78181591 3413
    (.node 78176243 8263
    (.node 78061567 317
    .empty
    .empty)
    .empty)
    (.node 78186431 73
    .empty
    .empty)))

private def compositeTree79 : CompositeWitnessTree :=
  (.node 79196191 641
    (.node 79069183 4999
    (.node 78187111 233
    (.node 78186623 59
    .empty
    .empty)
    .empty)
    (.node 79142911 79
    .empty
    .empty))
    (.node 80881663 67
    (.node 80790727 1733
    (.node 79209343 67
    .empty
    .empty)
    .empty)
    (.node 80996351 173
    .empty
    .empty)))

private def compositeTree80 : CompositeWitnessTree :=
  (.node 83428607 643
    (.node 83236561 277
    (.node 82777361 53
    (.node 81475783 919
    .empty
    .empty)
    .empty)
    (.node 83423503 859
    (.node 83247277 79
    .empty
    .empty)
    .empty))
    (.node 85775071 409
    (.node 84693883 167
    (.node 83769877 181
    .empty
    .empty)
    .empty)
    (.node 89146501 1153
    .empty
    .empty)))

private def compositeTree81 : CompositeWitnessTree :=
  (.node 90177277 113
    (.node 89511943 73
    (.node 89462101 211
    (.node 89456767 1033
    .empty
    .empty)
    .empty)
    (.node 90166441 2137
    (.node 89512693 131
    .empty
    .empty)
    .empty))
    (.node 93646831 499
    (.node 92273983 683
    (.node 92263333 149
    .empty
    .empty)
    .empty)
    (.node 93646843 223
    .empty
    .empty)))

private def compositeTree82 : CompositeWitnessTree :=
  (.node 96468991 83
    (.node 94401511 193
    (.node 93658351 9043
    (.node 93657847 2477
    .empty
    .empty)
    .empty)
    (.node 96468247 1789
    (.node 96456847 1013
    .empty
    .empty)
    .empty))
    (.node 96951853 113
    (.node 96950207 311
    (.node 96940847 89
    .empty
    .empty)
    .empty)
    (.node 96958447 67
    .empty
    .empty)))

private def compositeTree83 : CompositeWitnessTree :=
  (.node 100277887 1777
    (.node 98565391 487
    (.node 98553547 167
    (.node 97499071 8629
    .empty
    .empty)
    .empty)
    (.node 100274221 2971
    .empty
    .empty))
    (.node 100650463 4451
    (.node 100640767 67
    (.node 100401151 131
    .empty
    .empty)
    .empty)
    (.node 100650911 5821
    .empty
    .empty)))

private def compositeTree84 : CompositeWitnessTree :=
  (.node 71591231 5527
    (.node 56889487 3671
    (.node 51423871 97
    (.node 50200063 53
    compositeTree68
    compositeTree69)
    (.node 54421903 5879
    compositeTree70
    compositeTree71))
    (.node 64133983 3391
    (.node 61595353 3583
    compositeTree72
    compositeTree73)
    (.node 67121363 631
    compositeTree74
    compositeTree75)))
    (.node 81475231 443
    (.node 76975543 211
    (.node 74257153 4217
    compositeTree76
    compositeTree77)
    (.node 78186607 53
    compositeTree78
    compositeTree79))
    (.node 93649663 197
    (.node 89456701 7951
    compositeTree80
    compositeTree81)
    (.node 97062463 269
    compositeTree82
    compositeTree83))))

private def compositeTree85 : CompositeWitnessTree :=
  (.node 106249063 8237
    (.node 104248831 977
    (.node 103453183 463
    (.node 103434313 223
    .empty
    .empty)
    .empty)
    (.node 106229797 487
    (.node 105237967 449
    .empty
    .empty)
    .empty))
    (.node 108838823 61
    (.node 107065957 1877
    (.node 106594303 1873
    .empty
    .empty)
    .empty)
    (.node 108838843 4673
    .empty
    .empty)))

private def compositeTree86 : CompositeWitnessTree :=
  (.node 112072991 83
    (.node 110010367 389
    (.node 109735201 6829
    (.node 109101127 613
    .empty
    .empty)
    .empty)
    (.node 110592721 283
    (.node 110098063 313
    .empty
    .empty)
    .empty))
    (.node 114220291 1021
    (.node 113779711 53
    (.node 113767903 193
    .empty
    .empty)
    .empty)
    (.node 115177291 3257
    .empty
    .empty)))

private def compositeTree87 : CompositeWitnessTree :=
  (.node 116377727 67
    (.node 116088757 1181
    (.node 115479523 179
    (.node 115477931 107
    .empty
    .empty)
    .empty)
    (.node 116377061 887
    (.node 116124563 113
    .empty
    .empty)
    .empty))
    (.node 123882631 1283
    (.node 122222263 6653
    (.node 116383711 1213
    .empty
    .empty)
    .empty)
    (.node 123890047 89
    .empty
    .empty)))

private def compositeTree88 : CompositeWitnessTree :=
  (.node 124863601 53
    (.node 124847221 577
    (.node 124387327 883
    (.node 123903223 6827
    .empty
    .empty)
    .empty)
    (.node 124861951 4723
    .empty
    .empty))
    (.node 125574373 131
    (.node 124878847 71
    (.node 124878253 73
    .empty
    .empty)
    .empty)
    (.node 125581711 263
    .empty
    .empty)))

private def compositeTree89 : CompositeWitnessTree :=
  (.node 134216671 229
    (.node 133168897 109
    (.node 128244223 3821
    (.node 125837983 6829
    .empty
    .empty)
    .empty)
    (.node 134193151 1381
    (.node 134185003 131
    .empty
    .empty)
    .empty))
    (.node 135238783 6133
    (.node 135233023 1277
    (.node 134709247 2749
    .empty
    .empty)
    .empty)
    (.node 135241723 71
    .empty
    .empty)))

private def compositeTree90 : CompositeWitnessTree :=
  (.node 141592543 293
    (.node 135266303 127
    (.node 135265271 6101
    (.node 135249017 61
    .empty
    .empty)
    .empty)
    (.node 140516863 991
    (.node 140486383 73
    .empty
    .empty)
    .empty))
    (.node 143182463 103
    (.node 141621247 53
    (.node 141606007 3539
    .empty
    .empty)
    .empty)
    (.node 144293887 107
    .empty
    .empty)))

private def compositeTree91 : CompositeWitnessTree :=
  (.node 148503871 269
    (.node 144326647 9403
    (.node 144326563 229
    (.node 144310267 2239
    .empty
    .empty)
    .empty)
    (.node 145111753 1289
    (.node 145092097 6229
    .empty
    .empty)
    .empty))
    (.node 149683081 61
    (.node 148749511 3623
    (.node 148709887 61
    .empty
    .empty)
    .empty)
    (.node 149683711 739
    .empty
    .empty)))

private def compositeTree92 : CompositeWitnessTree :=
  (.node 155163263 4423
    (.node 153951103 829
    (.node 153941653 127
    (.node 153623263 409
    .empty
    .empty)
    .empty)
    (.node 153972703 3701
    .empty
    .empty))
    (.node 155188951 67
    (.node 155188063 157
    (.node 155170153 61
    .empty
    .empty)
    .empty)
    (.node 156121087 2683
    .empty
    .empty)))

private def compositeTree93 : CompositeWitnessTree :=
  (.node 158109157 229
    (.node 156378253 107
    (.node 156373247 317
    (.node 156372863 991
    .empty
    .empty)
    .empty)
    (.node 156760441 10061
    (.node 156396853 79
    .empty
    .empty)
    .empty))
    (.node 160333567 683
    (.node 159382297 9967
    (.node 158159383 241
    .empty
    .empty)
    .empty)
    (.node 161644543 239
    .empty
    .empty)))

private def compositeTree94 : CompositeWitnessTree :=
  (.node 165553643 191
    (.node 161985211 229
    (.node 161985191 9199
    (.node 161984597 541
    .empty
    .empty)
    .empty)
    (.node 162951541 127
    (.node 162004223 2341
    .empty
    .empty)
    .empty))
    (.node 166849783 1583
    (.node 165555167 73
    (.node 165554723 1259
    .empty
    .empty)
    .empty)
    (.node 166857727 53
    .empty
    .empty)))

private def compositeTree95 : CompositeWitnessTree :=
  (.node 178913341 617
    (.node 170957791 1571
    (.node 167119327 719
    (.node 166858751 967
    .empty
    .empty)
    .empty)
    (.node 178913311 59
    (.node 178305703 101
    .empty
    .empty)
    .empty))
    (.node 178990303 89
    (.node 178945783 113
    (.node 178913407 89
    .empty
    .empty)
    .empty)
    (.node 179010217 317
    .empty
    .empty)))

private def compositeTree96 : CompositeWitnessTree :=
  (.node 187315903 103
    (.node 186805951 127
    (.node 185836051 12433
    (.node 184548841 317
    .empty
    .empty)
    .empty)
    (.node 186901471 821
    .empty
    .empty))
    (.node 192389473 1493
    (.node 192380107 157
    (.node 190909951 227
    .empty
    .empty)
    .empty)
    (.node 192401947 223
    .empty
    .empty)))

private def compositeTree97 : CompositeWitnessTree :=
  (.node 194999551 373
    (.node 193900403 1289
    (.node 193897663 71
    (.node 193880227 1811
    .empty
    .empty)
    .empty)
    (.node 193916927 113
    (.node 193916543 73
    .empty
    .empty)
    .empty))
    (.node 199753727 109
    (.node 199752197 97
    (.node 197131723 83
    .empty
    .empty)
    .empty)
    (.node 200536201 677
    .empty
    .empty)))

private def compositeTree98 : CompositeWitnessTree :=
  (.node 206884351 379
    (.node 201301823 1319
    (.node 201300863 3089
    (.node 200572927 11813
    .empty
    .empty)
    .empty)
    (.node 206841343 109
    (.node 201326591 1223
    .empty
    .empty)
    .empty))
    (.node 208469983 811
    (.node 208056703 1499
    (.node 206906071 199
    .empty
    .empty)
    .empty)
    (.node 208497151 619
    .empty
    .empty)))

private def compositeTree99 : CompositeWitnessTree :=
  (.node 215744383 101
    (.node 214310911 1531
    (.node 213254143 59
    (.node 210501631 317
    .empty
    .empty)
    .empty)
    (.node 215366167 7817
    (.node 214318087 13963
    .empty
    .empty)
    .empty))
    (.node 217694143 83
    (.node 217677007 103
    (.node 217654607 167
    .empty
    .empty)
    .empty)
    (.node 218063863 2503
    .empty
    .empty)))

private def compositeTree100 : CompositeWitnessTree :=
  (.node 228278143 379
    (.node 224145967 101
    (.node 221182501 2113
    (.node 220020727 89
    .empty
    .empty)
    .empty)
    (.node 224829823 67
    .empty
    .empty))
    (.node 230940623 409
    (.node 230729503 4253
    (.node 230434277 269
    .empty
    .empty)
    .empty)
    (.node 230956031 59
    .empty
    .empty)))

private def compositeTree101 : CompositeWitnessTree :=
  (.node 156372847 281
    (.node 125837951 139
    (.node 115217447 2633
    (.node 108846587 7829
    compositeTree85
    compositeTree86)
    (.node 123896053 373
    compositeTree87
    compositeTree88))
    (.node 144295807 11171
    (.node 135241727 101
    compositeTree89
    compositeTree90)
    (.node 151879807 313
    compositeTree91
    compositeTree92)))
    (.node 192936511 347
    (.node 166858687 5087
    (.node 161978623 457
    compositeTree93
    compositeTree94)
    (.node 180332023 53
    compositeTree95
    compositeTree96))
    (.node 209790463 631
    (.node 200556541 331
    compositeTree97
    compositeTree98)
    (.node 218076871 1307
    compositeTree99
    compositeTree100))))

private def compositeTree102 : CompositeWitnessTree :=
  (.node 232783427 3529
    (.node 232249327 89
    (.node 232229467 251
    (.node 232216177 1297
    .empty
    .empty)
    .empty)
    (.node 232767487 10223
    (.node 232754567 109
    .empty
    .empty)
    .empty))
    (.node 247779967 101
    (.node 247761301 79
    (.node 240534001 14411
    .empty
    .empty)
    .empty)
    (.node 247787593 331
    .empty
    .empty)))

private def compositeTree103 : CompositeWitnessTree :=
  (.node 251675903 1399
    (.node 249738751 149
    (.node 249724927 1367
    (.node 249708541 983
    .empty
    .empty)
    .empty)
    (.node 251629823 67
    (.node 249756511 53
    .empty
    .empty)
    .empty))
    (.node 258555391 211
    (.node 258524341 1237
    (.node 252522481 6247
    .empty
    .empty)
    .empty)
    (.node 259213183 2503
    .empty
    .empty)))

private def compositeTree104 : CompositeWitnessTree :=
  (.node 268419071 3739
    (.node 268369967 181
    (.node 268353031 2707
    (.node 266436007 89
    .empty
    .empty)
    .empty)
    (.node 268370303 10159
    (.node 268370111 53
    .empty
    .empty)
    .empty))
    (.node 269779063 53
    (.node 268535831 14173
    (.node 268534633 10133
    .empty
    .empty)
    .empty)
    (.node 269825341 1523
    .empty
    .empty)))

private def compositeTree105 : CompositeWitnessTree :=
  (.node 274169143 7349
    (.node 270532607 83
    (.node 270499577 2647
    (.node 270450437 83
    .empty
    .empty)
    .empty)
    (.node 272060413 269
    .empty
    .empty))
    (.node 286333183 14683
    (.node 283246591 113
    (.node 281009023 1051
    .empty
    .empty)
    .empty)
    (.node 286364227 1223
    .empty
    .empty)))

private def compositeTree106 : CompositeWitnessTree :=
  (.node 299843581 89
    (.node 288653311 59
    (.node 288591871 4783
    (.node 288579583 193
    .empty
    .empty)
    .empty)
    (.node 299714647 8923
    (.node 290206141 137
    .empty
    .empty)
    .empty))
    (.node 307245703 157
    (.node 306182143 839
    (.node 306146377 14447
    .empty
    .empty)
    .empty)
    (.node 307246273 10009
    .empty
    .empty)))

private def compositeTree107 : CompositeWitnessTree :=
  (.node 312240127 2339
    (.node 309665527 2347
    (.node 309642271 53
    (.node 308065951 79
    .empty
    .empty)
    .empty)
    (.node 310302401 101
    (.node 309665791 131
    .empty
    .empty)
    .empty))
    (.node 312745687 599
    (.node 312705023 277
    (.node 312664063 223
    .empty
    .empty)
    .empty)
    (.node 312746431 607
    .empty
    .empty)))

private def compositeTree108 : CompositeWitnessTree :=
  (.node 323984383 3727
    (.node 323078143 61
    (.node 321446143 13267
    (.node 316601983 127
    .empty
    .empty)
    .empty)
    (.node 323968783 2539
    (.node 323521837 15919
    .empty
    .empty)
    .empty))
    (.node 324005887 16787
    (.node 324005881 3847
    (.node 323985407 107
    .empty
    .empty)
    .empty)
    (.node 326303743 3517
    .empty
    .empty)))

private def compositeTree109 : CompositeWitnessTree :=
  (.node 357826561 491
    (.node 338774893 149
    (.node 334246903 3389
    (.node 334238623 97
    .empty
    .empty)
    .empty)
    (.node 342006751 1777
    .empty
    .empty))
    (.node 360710143 139
    (.node 358001893 2087
    (.node 357892063 61
    .empty
    .empty)
    .empty)
    (.node 370882417 173
    .empty
    .empty)))

private def compositeTree110 : CompositeWitnessTree :=
  (.node 382857247 1217
    (.node 374635903 127
    (.node 374633341 101
    (.node 374587391 5623
    .empty
    .empty)
    .empty)
    (.node 377538817 59
    (.node 374636543 15173
    .empty
    .empty)
    .empty))
    (.node 385826647 61
    (.node 385805311 2473
    (.node 384778213 487
    .empty
    .empty)
    .empty)
    (.node 385827391 103
    .empty
    .empty)))

private def compositeTree111 : CompositeWitnessTree :=
  (.node 387827983 191
    (.node 387778471 131
    (.node 387763391 401
    (.node 385875967 263
    .empty
    .empty)
    .empty)
    (.node 387800143 8123
    (.node 387789823 373
    .empty
    .empty)
    .empty))
    (.node 389998927 1709
    (.node 389464063 1601
    (.node 387833023 409
    .empty
    .empty)
    .empty)
    (.node 390662143 7841
    .empty
    .empty)))

private def compositeTree112 : CompositeWitnessTree :=
  (.node 401111551 2269
    (.node 399434303 17597
    (.node 398934463 313
    (.node 394264063 367
    .empty
    .empty)
    .empty)
    (.node 401096671 1009
    (.node 399504407 53
    .empty
    .empty)
    .empty))
    (.node 402602491 1321
    (.node 401604607 127
    (.node 401145343 97
    .empty
    .empty)
    .empty)
    (.node 402603583 71
    .empty
    .empty)))

private def compositeTree113 : CompositeWitnessTree :=
  (.node 413737033 1693
    (.node 411336703 157
    (.node 402652391 2551
    (.node 402652031 967
    .empty
    .empty)
    .empty)
    (.node 411390943 229
    .empty
    .empty))
    (.node 413796223 6151
    (.node 413768617 67
    (.node 413743933 619
    .empty
    .empty)
    .empty)
    (.node 416841727 9437
    .empty
    .empty)))

private def compositeTree114 : CompositeWitnessTree :=
  (.node 428638207 317
    (.node 420066001 1493
    (.node 417217153 191
    (.node 417189217 3571
    .empty
    .empty)
    .empty)
    (.node 424995847 71
    (.node 424919647 163
    .empty
    .empty)
    .empty))
    (.node 435309283 389
    (.node 432012487 53
    (.node 431980543 71
    .empty
    .empty)
    .empty)
    (.node 435309311 149
    .empty
    .empty)))

private def compositeTree115 : CompositeWitnessTree :=
  (.node 438896767 131
    (.node 436934143 719
    (.node 436404511 103
    (.node 436127743 409
    .empty
    .empty)
    .empty)
    (.node 438466183 16097
    (.node 438298813 1433
    .empty
    .empty)
    .empty))
    (.node 444849151 71
    (.node 441479263 541
    (.node 438940807 4951
    .empty
    .empty)
    .empty)
    (.node 446164351 223
    .empty
    .empty)))

private def compositeTree116 : CompositeWitnessTree :=
  (.node 465508543 853
    (.node 464350591 59
    (.node 461911721 2749
    (.node 455118847 7247
    .empty
    .empty)
    .empty)
    (.node 465477631 4871
    (.node 464694751 967
    .empty
    .empty)
    .empty))
    (.node 465534847 1181
    (.node 465510467 233
    (.node 465509111 97
    .empty
    .empty)
    .empty)
    (.node 465566411 1153
    .empty
    .empty)))

private def compositeTree117 : CompositeWitnessTree :=
  (.node 503326391 19219
    (.node 499511293 199
    (.node 499454341 709
    (.node 499371391 479
    .empty
    .empty)
    .empty)
    (.node 503318687 53
    .empty
    .empty))
    (.node 517067743 67
    (.node 517017847 109
    (.node 513071617 101
    .empty
    .empty)
    .empty)
    (.node 517111807 6961
    .empty
    .empty)))

private def compositeTree118 : CompositeWitnessTree :=
  (.node 371660923 1559
    (.node 286364543 353
    (.node 266337541 131
    (.node 248741887 3931
    compositeTree102
    compositeTree103)
    (.node 270270463 163
    compositeTree104
    compositeTree105))
    (.node 313979437 1301
    (.node 307953661 10771
    compositeTree106
    compositeTree107)
    (.node 333754207 3301
    compositeTree108
    compositeTree109)))
    (.node 417067921 7331
    (.node 391184383 8819
    (.node 385872931 233
    compositeTree110
    compositeTree111)
    (.node 402604031 103
    compositeTree112
    compositeTree113))
    (.node 449705023 173
    (.node 435317551 109
    compositeTree114
    compositeTree115)
    (.node 495530527 769
    compositeTree116
    compositeTree117))))

private def compositeTree119 : CompositeWitnessTree :=
  (.node 537072203 353
    (.node 536803327 5197
    (.node 536740223 6011
    (.node 518520823 107
    .empty
    .empty)
    .empty)
    (.node 537006143 107
    (.node 536870911 233
    .empty
    .empty)
    .empty))
    (.node 540943783 109
    (.node 539655847 7057
    (.node 537358333 61
    .empty
    .empty)
    .empty)
    (.node 540966143 113
    .empty
    .empty)))

private def compositeTree120 : CompositeWitnessTree :=
  (.node 544120831 5903
    (.node 541064011 107
    (.node 541048831 97
    (.node 540999167 97
    .empty
    .empty)
    .empty)
    (.node 541064527 8233
    (.node 541064191 131
    .empty
    .empty)
    .empty))
    (.node 562835551 661
    (.node 560050807 131
    (.node 557629543 67
    .empty
    .empty)
    .empty)
    (.node 564321607 59
    .empty
    .empty)))

private def compositeTree121 : CompositeWitnessTree :=
  (.node 572729063 16561
    (.node 567210367 179
    (.node 566488861 83
    (.node 566484991 15541
    .empty
    .empty)
    .empty)
    (.node 567279487 79
    (.node 567271423 97
    .empty
    .empty)
    .empty))
    (.node 577135387 67
    (.node 577121477 269
    (.node 573525247 997
    .empty
    .empty)
    .empty)
    (.node 577241087 2287
    .empty
    .empty)))

private def compositeTree122 : CompositeWitnessTree :=
  (.node 607584253 421
    (.node 599687167 14713
    (.node 598734847 67
    (.node 594839551 73
    .empty
    .empty)
    .empty)
    (.node 607551481 389
    .empty
    .empty))
    (.node 615508573 197
    (.node 614610943 4591
    (.node 612293047 53
    .empty
    .empty)
    .empty)
    (.node 615520831 113
    .empty
    .empty)))

private def compositeTree123 : CompositeWitnessTree :=
  (.node 620680327 79
    (.node 619255981 139
    (.node 617737213 113
    (.node 615841663 1289
    .empty
    .empty)
    .empty)
    (.node 620258887 281
    (.node 620085541 3947
    .empty
    .empty)
    .empty))
    (.node 624480223 23041
    (.node 623862571 709
    (.node 621012541 89
    .empty
    .empty)
    .empty)
    (.node 624484351 97
    .empty
    .empty)))

private def compositeTree124 : CompositeWitnessTree :=
  (.node 633208831 1571
    (.node 625492991 14731
    (.node 625457773 79
    (.node 625340413 67
    .empty
    .empty)
    .empty)
    (.node 628584493 167
    (.node 625524733 9679
    .empty
    .empty)
    .empty))
    (.node 637534207 509
    (.node 637532383 419
    (.node 637417471 743
    .empty
    .empty)
    .empty)
    (.node 641334271 16477
    .empty
    .empty)))

private def compositeTree125 : CompositeWitnessTree :=
  (.node 668421601 263
    (.node 648011743 347
    (.node 648011647 14891
    (.node 648003583 79
    .empty
    .empty)
    .empty)
    (.node 652600831 71
    (.node 651806167 61
    .empty
    .empty)
    .empty))
    (.node 683831167 61
    (.node 678637681 157
    (.node 671135743 103
    .empty
    .empty)
    .empty)
    (.node 713172013 107
    .empty
    .empty)))

private def compositeTree126 : CompositeWitnessTree :=
  (.node 738106687 101
    (.node 721414783 167
    (.node 721332223 113
    (.node 716102143 5237
    .empty
    .empty)
    .empty)
    (.node 721418911 487
    .empty
    .empty))
    (.node 747600031 487
    (.node 743344207 1063
    (.node 743339903 197
    .empty
    .empty)
    .empty)
    (.node 747605503 6691
    .empty
    .empty)))

private def compositeTree127 : CompositeWitnessTree :=
  (.node 769495303 1187
    (.node 749269523 479
    (.node 749268943 79
    (.node 749197237 167
    .empty
    .empty)
    .empty)
    (.node 768604741 59
    (.node 763548637 3109
    .empty
    .empty)
    .empty))
    (.node 769652581 59
    (.node 769607791 4603
    (.node 769560823 11003
    .empty
    .empty)
    .empty)
    (.node 769654783 211
    .empty
    .empty)))

private def compositeTree128 : CompositeWitnessTree :=
  (.node 775644223 557
    (.node 771656623 233
    (.node 771227647 109
    (.node 771227551 21841
    .empty
    .empty)
    .empty)
    (.node 775601663 457
    (.node 775460747 67
    .empty
    .empty)
    .empty))
    (.node 788384767 2521
    (.node 787349503 53
    (.node 780048223 53
    .empty
    .empty)
    .empty)
    (.node 788432143 103
    .empty
    .empty)))

private def compositeTree129 : CompositeWitnessTree :=
  (.node 805125631 1493
    (.node 802225663 71
    (.node 802144807 89
    (.node 798913057 2819
    .empty
    .empty)
    .empty)
    (.node 803207683 83
    (.node 803111167 151
    .empty
    .empty)
    .empty))
    (.node 805204991 53
    (.node 805175263 5059
    (.node 805158911 109
    .empty
    .empty)
    .empty)
    (.node 805206847 1201
    .empty
    .empty)))

private def compositeTree130 : CompositeWitnessTree :=
  (.node 822781951 1669
    (.node 805305343 211
    (.node 805304783 113
    (.node 805300031 3037
    .empty
    .empty)
    .empty)
    (.node 805306367 15683
    .empty
    .empty))
    (.node 834434311 61
    (.node 833873701 1373
    (.node 832155607 89
    .empty
    .empty)
    .empty)
    (.node 841900531 233
    .empty
    .empty)))

private def compositeTree131 : CompositeWitnessTree :=
  (.node 864026623 6091
    (.node 863886511 1289
    (.node 861464671 6571
    (.node 856530943 17957
    .empty
    .empty)
    .empty)
    (.node 864024151 271
    (.node 863920327 149
    .empty
    .empty)
    .empty))
    (.node 872307487 229
    (.node 868864141 8741
    (.node 868838911 53
    .empty
    .empty)
    .empty)
    (.node 872415223 547
    .empty
    .empty)))

private def compositeTree132 : CompositeWitnessTree :=
  (.node 882576511 53
    (.node 880790527 59
    (.node 877887487 3163
    (.node 877718791 643
    .empty
    .empty)
    .empty)
    (.node 880838653 229
    .empty
    .empty))
    (.node 896583901 97
    (.node 896583871 431
    (.node 889905151 647
    .empty
    .empty)
    .empty)
    (.node 896700641 659
    .empty
    .empty)))

private def compositeTree133 : CompositeWitnessTree :=
  (.node 923823443 53
    (.node 911165911 97
    (.node 910230703 107
    (.node 904432897 569
    .empty
    .empty)
    .empty)
    (.node 923686051 4423
    (.node 921737111 313
    .empty
    .empty)
    .empty))
    (.node 923856253 5309
    (.node 923856181 337
    (.node 923824127 167
    .empty
    .empty)
    .empty)
    (.node 928864711 2267
    .empty
    .empty)))

private def compositeTree134 : CompositeWitnessTree :=
  (.node 931135483 11471
    (.node 931018223 257
    (.node 931016791 67
    (.node 928996511 61
    .empty
    .empty)
    .empty)
    (.node 931128161 349
    .empty
    .empty))
    (.node 985530367 109
    (.node 977774263 53
    (.node 957111817 67
    .empty
    .empty)
    .empty)
    (.node 991030783 233
    .empty
    .empty)))

private def compositeTree135 : CompositeWitnessTree :=
  (.node 747605941 4679
    (.node 615809023 16699
    (.node 566424031 97
    (.node 540976801 331
    compositeTree119
    compositeTree120)
    (.node 577306591 7121
    compositeTree121
    compositeTree122))
    (.node 647940767 433
    (.node 624492541 14633
    compositeTree123
    compositeTree124)
    (.node 715653247 10333
    compositeTree125
    compositeTree126)))
    (.node 841916407 27953
    (.node 788529151 1171
    (.node 771133471 109
    compositeTree127
    compositeTree128)
    (.node 805206911 7681
    compositeTree129
    compositeTree130))
    (.node 896763961 4651
    (.node 872761951 103
    compositeTree131
    compositeTree132)
    (.node 928992971 29851
    compositeTree133
    compositeTree134))))

private def compositeTree136 : CompositeWitnessTree :=
  (.node 998895613 311
    (.node 994992127 25013
    (.node 991150597 277
    (.node 991120177 12539
    .empty
    .empty)
    .empty)
    (.node 998893561 1039
    (.node 995049463 173
    .empty
    .empty)
    .empty))
    (.node 1004594893 12671
    (.node 999026047 101
    (.node 998954743 877
    .empty
    .empty)
    .empty)
    (.node 1006650311 79
    .empty
    .empty)))

private def compositeTree137 : CompositeWitnessTree :=
  (.node 1034223103 103
    (.node 1034034241 61
    (.node 1006733887 53
    (.node 1006652783 1249
    .empty
    .empty)
    .empty)
    (.node 1034221567 1567
    (.node 1034035711 59
    .empty
    .empty)
    .empty))
    (.node 1057808671 2531
    (.node 1036148863 151
    (.node 1034223583 173
    .empty
    .empty)
    .empty)
    (.node 1073412127 53
    .empty
    .empty)))

private def compositeTree138 : CompositeWitnessTree :=
  (.node 1074147343 53
    (.node 1073733631 8941
    (.node 1073676223 103
    (.node 1073545183 1483
    .empty
    .empty)
    .empty)
    (.node 1074012287 1867
    (.node 1074012223 59
    .empty
    .empty)
    .empty))
    (.node 1079301367 157
    (.node 1077665761 71
    (.node 1074716407 7027
    .empty
    .empty)
    .empty)
    (.node 1081065463 113
    .empty
    .empty)))

private def compositeTree139 : CompositeWitnessTree :=
  (.node 1115259127 263
    (.node 1082130431 163
    (.node 1082130271 947
    (.node 1082097151 3019
    .empty
    .empty)
    .empty)
    (.node 1115254561 719
    .empty
    .empty))
    (.node 1134404353 2633
    (.node 1132986367 61
    (.node 1132843741 8641
    .empty
    .empty)
    .empty)
    (.node 1134416407 4507
    .empty
    .empty)))

private def compositeTree140 : CompositeWitnessTree :=
  (.node 1154381791 3547
    (.node 1149906943 269
    (.node 1145462783 73
    (.node 1145459647 61
    .empty
    .empty)
    .empty)
    (.node 1154294263 7237
    (.node 1154270783 677
    .empty
    .empty)
    .empty))
    (.node 1159626751 1201
    (.node 1154613247 3877
    (.node 1154480707 12037
    .empty
    .empty)
    .empty)
    (.node 1160824831 127
    .empty
    .empty)))

private def compositeTree141 : CompositeWitnessTree :=
  (.node 1215168511 571
    (.node 1199220247 6361
    (.node 1188030847 1699
    (.node 1172307967 829
    .empty
    .empty)
    .empty)
    (.node 1215102463 59
    (.node 1199366143 241
    .empty
    .empty)
    .empty))
    (.node 1231467703 761
    (.node 1228914913 9277
    (.node 1224727423 359
    .empty
    .empty)
    .empty)
    (.node 1231805257 317
    .empty
    .empty)))

private def compositeTree142 : CompositeWitnessTree :=
  (.node 1250680831 809
    (.node 1242025087 61
    (.node 1241511541 67
    (.node 1241211317 15881
    .empty
    .empty)
    .empty)
    (.node 1250582503 821
    (.node 1248960511 83
    .empty
    .empty)
    .empty))
    (.node 1255162297 8237
    (.node 1251175423 263
    (.node 1250982911 647
    .empty
    .empty)
    .empty)
    (.node 1266286591 101
    .empty
    .empty)))

private def compositeTree143 : CompositeWitnessTree :=
  (.node 1331697361 521
    (.node 1295941631 97
    (.node 1293156223 977
    (.node 1285908527 181
    .empty
    .empty)
    .empty)
    (.node 1324437791 12809
    .empty
    .empty))
    (.node 1355102143 2029
    (.node 1334857723 71
    (.node 1331924311 127
    .empty
    .empty)
    .empty)
    (.node 1357349527 409
    .empty
    .empty)))

private def compositeTree144 : CompositeWitnessTree :=
  (.node 1498349311 131
    (.node 1476383347 4451
    (.node 1476214783 31883
    (.node 1443204011 3889
    .empty
    .empty)
    .empty)
    (.node 1498075211 1747
    (.node 1476383743 457
    .empty
    .empty)
    .empty))
    (.node 1527004057 593
    (.node 1498539071 79
    (.node 1498525663 89
    .empty
    .empty)
    .empty)
    (.node 1527283711 4987
    .empty
    .empty)))

private def compositeTree145 : CompositeWitnessTree :=
  (.node 1551082927 17231
    (.node 1542267007 643
    (.node 1542258181 61
    (.node 1539121663 20149
    .empty
    .empty)
    .empty)
    (.node 1543491967 61
    (.node 1543306591 2341
    .empty
    .empty)
    .empty))
    (.node 1557666043 73
    (.node 1551332863 6421
    (.node 1551287713 173
    .empty
    .empty)
    .empty)
    (.node 1559995711 6089
    .empty
    .empty)))

private def compositeTree146 : CompositeWitnessTree :=
  (.node 1598017583 307
    (.node 1597737191 151
    (.node 1596981247 67
    (.node 1576856767 103
    .empty
    .empty)
    .empty)
    (.node 1597833227 151
    (.node 1597826623 20521
    .empty
    .empty)
    .empty))
    (.node 1604571181 619
    (.node 1604386813 103
    (.node 1598026267 53
    .empty
    .empty)
    .empty)
    (.node 1606124287 157
    .empty
    .empty)))

private def compositeTree147 : CompositeWitnessTree :=
  (.node 1610414591 3929
    (.node 1610406911 163
    (.node 1610350591 839
    (.node 1610317823 1663
    .empty
    .empty)
    .empty)
    (.node 1610414587 137
    .empty
    .empty))
    (.node 1610608127 349
    (.node 1610600447 1823
    (.node 1610600423 71
    .empty
    .empty)
    .empty)
    (.node 1610609551 197
    .empty
    .empty)))

private def compositeTree148 : CompositeWitnessTree :=
  (.node 1667694463 947
    (.node 1654946143 733
    (.node 1645641721 227
    (.node 1645373161 151
    .empty
    .empty)
    .empty)
    (.node 1655248501 73
    (.node 1655074471 38651
    .empty
    .empty)
    .empty))
    (.node 1714140601 157
    (.node 1668284413 59
    (.node 1667694583 131
    .empty
    .empty)
    .empty)
    (.node 1714238887 251
    .empty
    .empty)))

private def compositeTree149 : CompositeWitnessTree :=
  (.node 1741236851 59
    (.node 1727839831 9007
    (.node 1727605783 457
    (.node 1714454527 827
    .empty
    .empty)
    .empty)
    (.node 1737677791 83
    (.node 1728049951 131
    .empty
    .empty)
    .empty))
    (.node 1741270183 97
    (.node 1741237151 22277
    (.node 1741236863 7129
    .empty
    .empty)
    .empty)
    (.node 1741518847 131
    .empty
    .empty)))

private def compositeTree150 : CompositeWitnessTree :=
  (.node 1765914613 167
    (.node 1761677311 227
    (.node 1761569023 26879
    (.node 1751220223 53
    .empty
    .empty)
    .empty)
    (.node 1765639933 53
    (.node 1765628191 89
    .empty
    .empty)
    .empty))
    (.node 1793401283 71
    (.node 1779675133 1811
    (.node 1770661807 197
    .empty
    .empty)
    .empty)
    (.node 1793527927 3119
    .empty
    .empty)))

private def compositeTree151 : CompositeWitnessTree :=
  (.node 1861853023 367
    (.node 1857402103 71
    (.node 1857076063 53
    (.node 1847717881 23767
    .empty
    .empty)
    .empty)
    (.node 1858779007 61
    .empty
    .empty))
    (.node 1862265641 223
    (.node 1862256323 5749
    (.node 1862036447 6361
    .empty
    .empty)
    .empty)
    (.node 1862266831 1783
    .empty
    .empty)))

private def compositeTree152 : CompositeWitnessTree :=
  (.node 1442663071 233
    (.node 1145456911 109
    (.node 1073480063 251
    (.node 1006652561 61
    compositeTree136
    compositeTree137)
    (.node 1081954303 71
    compositeTree138
    compositeTree139))
    (.node 1235474431 3769
    (.node 1172307943 61
    compositeTree140
    compositeTree141)
    (.node 1275068383 113
    compositeTree142
    compositeTree143)))
    (.node 1645345783 457
    (.node 1574506783 4603
    (.node 1536930943 59
    compositeTree144
    compositeTree145)
    (.node 1606216207 1319
    compositeTree146
    compositeTree147))
    (.node 1744830463 229
    (.node 1714454263 181
    compositeTree148
    compositeTree149)
    (.node 1847364097 37699
    compositeTree150
    compositeTree151))))

private def compositeTree153 : CompositeWitnessTree :=
  (.node 1998061567 137
    (.node 1982300833 641
    (.node 1982135293 1097
    (.node 1982122111 21323
    .empty
    .empty)
    .empty)
    (.node 1997725991 1567
    (.node 1989885943 103
    .empty
    .empty)
    .empty))
    (.node 2013407183 4021
    (.node 2013407177 197
    (.node 2013407167 2011
    .empty
    .empty)
    .empty)
    (.node 2056481527 109
    .empty
    .empty)))

private def compositeTree154 : CompositeWitnessTree :=
  (.node 2147213311 71
    (.node 2130702367 61
    (.node 2115617311 61
    (.node 2068447231 61
    .empty
    .empty)
    .empty)
    (.node 2147090431 7247
    (.node 2146962431 191
    .empty
    .empty)
    .empty))
    (.node 2163820543 67
    (.node 2158602751 10513
    (.node 2155347967 157
    .empty
    .empty)
    .empty)
    (.node 2163867647 2161
    .empty
    .empty)))

private def compositeTree155 : CompositeWitnessTree :=
  (.node 2265478273 677
    (.node 2164256767 353
    (.node 2163996671 1747
    (.node 2163908521 83
    .empty
    .empty)
    .empty)
    (.node 2193350077 43499
    (.node 2164260863 113
    .empty
    .empty)
    .empty))
    (.node 2265696127 109
    (.node 2265525061 8069
    (.node 2265481027 89
    .empty
    .empty)
    .empty)
    (.node 2290925563 313
    .empty
    .empty)))

private def compositeTree156 : CompositeWitnessTree :=
  (.node 2308588543 103
    (.node 2303797927 1307
    (.node 2303379703 61
    (.node 2301632383 467
    .empty
    .empty)
    .empty)
    (.node 2308541551 24421
    .empty
    .empty))
    (.node 2308763647 263
    (.node 2308701943 137
    (.node 2308634623 1291
    .empty
    .empty)
    .empty)
    (.node 2308767743 317
    .empty
    .empty)))

private def compositeTree157 : CompositeWitnessTree :=
  (.node 2379992191 229
    (.node 2376061951 2699
    (.node 2321788093 599
    (.node 2321787751 139
    .empty
    .empty)
    .empty)
    (.node 2379357823 107
    (.node 2379027631 2129
    .empty
    .empty)
    .empty))
    (.node 2449025023 347
    (.node 2430076927 883
    (.node 2391438463 73
    .empty
    .empty)
    .empty)
    (.node 2449454263 6199
    .empty
    .empty)))

private def compositeTree158 : CompositeWitnessTree :=
  (.node 2483008357 15601
    (.node 2463529213 151
    (.node 2463529183 379
    (.node 2463217663 631
    .empty
    .empty)
    .empty)
    (.node 2482424941 59
    (.node 2482095871 151
    .empty
    .empty)
    .empty))
    (.node 2587885303 83
    (.node 2567667457 45893
    (.node 2501971903 983
    .empty
    .empty)
    .empty)
    (.node 2587885567 12473
    .empty
    .empty)))

private def compositeTree159 : CompositeWitnessTree :=
  (.node 2648740333 36761
    (.node 2592079871 263
    (.node 2592076567 5923
    (.node 2592065533 27917
    .empty
    .empty)
    .empty)
    (.node 2610429823 46771
    (.node 2610402943 113
    .empty
    .empty)
    .empty))
    (.node 2669723647 36919
    (.node 2669596543 293
    (.node 2648875583 89
    .empty
    .empty)
    .empty)
    (.node 2670033661 149
    .empty
    .empty)))

private def compositeTree160 : CompositeWitnessTree :=
  (.node 2863136383 743
    (.node 2862614527 61
    (.node 2862613471 1123
    (.node 2848942303 107
    .empty
    .empty)
    .empty)
    (.node 2862616573 11393
    .empty
    .empty))
    (.node 2864405911 3923
    (.node 2864163487 1129
    (.node 2863136767 149
    .empty
    .empty)
    .empty)
    (.node 2864406133 127
    .empty
    .empty)))

private def compositeTree161 : CompositeWitnessTree :=
  (.node 2997078143 449
    (.node 2952781471 5059
    (.node 2952766783 40993
    (.node 2885675647 179
    .empty
    .empty)
    .empty)
    (.node 2952784381 2113
    (.node 2952781567 307
    .empty
    .empty)
    .empty))
    (.node 3074418967 1951
    (.node 3054559231 71
    (.node 3054307327 15451
    .empty
    .empty)
    .empty)
    (.node 3078594913 103
    .empty
    .empty)))

private def compositeTree162 : CompositeWitnessTree :=
  (.node 3144714367 73
    (.node 3086613247 3461
    (.node 3084910207 7247
    (.node 3084887053 4327
    .empty
    .empty)
    .empty)
    (.node 3102670751 103
    (.node 3102664703 14533
    .empty
    .empty)
    .empty))
    (.node 3196059583 53
    (.node 3195474383 1847
    (.node 3154091791 941
    .empty
    .empty)
    .empty)
    (.node 3204038743 3313
    .empty
    .empty)))

private def compositeTree163 : CompositeWitnessTree :=
  (.node 3221200841 691
    (.node 3220701151 79
    (.node 3220308031 953
    (.node 3212432407 5167
    .empty
    .empty)
    .empty)
    (.node 3220827391 971
    (.node 3220819933 73
    .empty
    .empty)
    .empty))
    (.node 3221225471 431
    (.node 3221218303 227
    (.node 3221200847 73
    .empty
    .empty)
    .empty)
    (.node 3290680801 53
    .empty
    .empty)))

private def compositeTree164 : CompositeWitnessTree :=
  (.node 3336148807 26683
    (.node 3328904167 211
    (.node 3310413823 17291
    (.node 3290882047 131
    .empty
    .empty)
    .empty)
    (.node 3335555401 101
    .empty
    .empty))
    (.node 3360940333 151
    (.node 3356647423 1013
    (.node 3337724671 3529
    .empty
    .empty)
    .empty)
    (.node 3367602127 37831
    .empty
    .empty)))

private def compositeTree165 : CompositeWitnessTree :=
  (.node 3455546047 163
    (.node 3451471063 691
    (.node 3428907007 359
    (.node 3428844541 113
    .empty
    .empty)
    .empty)
    (.node 3455473663 269
    (.node 3455266901 71
    .empty
    .empty)
    .empty))
    (.node 3456079303 887
    (.node 3455681311 67
    (.node 3455671423 137
    .empty
    .empty)
    .empty)
    (.node 3456096607 71
    .empty
    .empty)))

private def compositeTree166 : CompositeWitnessTree :=
  (.node 3495471127 311
    (.node 3489021847 4261
    (.node 3482755063 647
    (.node 3482474287 79
    .empty
    .empty)
    .empty)
    (.node 3489654061 59
    (.node 3489229951 61
    .empty
    .empty)
    .empty))
    (.node 3523354591 2729
    (.node 3510906961 1459
    (.node 3506390527 83
    .empty
    .empty)
    .empty)
    (.node 3530358577 229
    .empty
    .empty)))

private def compositeTree167 : CompositeWitnessTree :=
  (.node 3617731591 73
    (.node 3559350271 13613
    (.node 3541324351 58189
    (.node 3531843583 157
    .empty
    .empty)
    .empty)
    (.node 3569364991 131
    (.node 3566927863 10079
    .empty
    .empty)
    .empty))
    (.node 3715297303 239
    (.node 3695435767 13721
    (.node 3695049983 331
    .empty
    .empty)
    .empty)
    (.node 3715695901 421
    .empty
    .empty)))

private def compositeTree168 : CompositeWitnessTree :=
  (.node 3724275703 59
    (.node 3724072861 59
    (.node 3724067167 709
    (.node 3716129503 53
    .empty
    .empty)
    .empty)
    (.node 3724083743 53
    .empty
    .empty))
    (.node 3848290801 839
    (.node 3724537213 107
    (.node 3724512647 59
    .empty
    .empty)
    .empty)
    (.node 3942115327 167
    .empty
    .empty)))

private def compositeTree169 : CompositeWitnessTree :=
  (.node 2885152681 2927
    (.node 2318832127 683
    (.node 2163907231 617
    (.node 2068068487 761
    compositeTree153
    compositeTree154)
    (.node 2299790431 397
    compositeTree155
    compositeTree156))
    (.node 2588212663 1103
    (.node 2462785063 389
    compositeTree157
    compositeTree158)
    (.node 2674041343 1063
    compositeTree159
    compositeTree160)))
    (.node 3419124733 113
    (.node 3212215813 281
    (.node 3084345727 107
    compositeTree161
    compositeTree162)
    (.node 3290691583 157
    compositeTree163
    compositeTree164))
    (.node 3531749503 32141
    (.node 3482473727 97
    compositeTree165
    compositeTree166)
    (.node 3715971887 3571
    compositeTree167
    compositeTree168))))

private def compositeTree170 : CompositeWitnessTree :=
  (.node 4103824093 151
    (.node 3980263423 83
    (.node 3964479487 61
    (.node 3964270591 1621
    .empty
    .empty)
    .empty)
    (.node 3996090367 307
    (.node 3995451983 10501
    .empty
    .empty)
    .empty))
    (.node 4231234687 73
    (.node 4136862901 53
    (.node 4136142847 18427
    .empty
    .empty)
    .empty)
    (.node 4261404481 3931
    .empty
    .empty)))

private def compositeTree171 : CompositeWitnessTree :=
  (.node 4294967293 9241
    (.node 4294436863 21407
    (.node 4293924343 6803
    (.node 4293921791 1889
    .empty
    .empty)
    .empty)
    (.node 4294959103 59
    (.node 4294443007 33601
    .empty
    .empty)
    .empty))
    (.node 4316421127 59671
    (.node 4298865631 229
    (.node 4295811313 443
    .empty
    .empty)
    .empty)
    (.node 4317246697 60737
    .empty
    .empty)))

private def compositeTree172 : CompositeWitnessTree :=
  (.node 4617918427 269
    (.node 4530961867 23081
    (.node 4496144383 59
    (.node 4461036511 347
    .empty
    .empty)
    .empty)
    (.node 4617369187 181
    (.node 4530962431 64279
    .empty
    .empty)
    .empty))
    (.node 4643790847 269
    (.node 4617928703 67
    (.node 4617922831 1499
    .empty
    .empty)
    .empty)
    (.node 4644121021 11593
    .empty
    .empty)))

private def compositeTree173 : CompositeWitnessTree :=
  (.node 4860374821 73
    (.node 4752998113 9283
    (.node 4752123391 4603
    (.node 4745788393 2473
    .empty
    .empty)
    .empty)
    (.node 4797759487 12583
    .empty
    .empty))
    (.node 4898422783 1129
    (.node 4897824823 67559
    (.node 4860408823 36979
    .empty
    .empty)
    .empty)
    (.node 4898914303 71
    .empty
    .empty)))

private def compositeTree174 : CompositeWitnessTree :=
  (.node 4927059967 419
    (.node 4926439423 199
    (.node 4917562423 28031
    (.node 4915931263 431
    .empty
    .empty)
    .empty)
    (.node 4927058911 18517
    (.node 4927058431 113
    .empty
    .empty)
    .empty))
    (.node 4954629181 547
    (.node 4953855007 35747
    (.node 4927258591 61
    .empty
    .empty)
    .empty)
    (.node 4954648561 1021
    .empty
    .empty)))

private def compositeTree175 : CompositeWitnessTree :=
  (.node 5061381307 389
    (.node 4968100351 21061
    (.node 4966046167 677
    (.node 4965430783 2683
    .empty
    .empty)
    .empty)
    (.node 5023671007 659
    (.node 5001807301 61
    .empty
    .empty)
    .empty))
    (.node 5175770623 6217
    (.node 5172624823 83
    (.node 5143138303 439
    .empty
    .empty)
    .empty)
    (.node 5183635447 1301
    .empty
    .empty)))

private def compositeTree176 : CompositeWitnessTree :=
  (.node 5697884581 3529
    (.node 5327697247 461
    (.node 5297751167 281
    (.node 5184094207 457
    .empty
    .empty)
    .empty)
    (.node 5683153543 383
    (.node 5347817983 4889
    .empty
    .empty)
    .empty))
    (.node 5728789993 71
    (.node 5726273023 11351
    (.node 5726265343 73
    .empty
    .empty)
    .empty)
    (.node 5770652287 293
    .empty
    .empty)))

private def compositeTree177 : CompositeWitnessTree :=
  (.node 6108016231 83
    (.node 5946719231 373
    (.node 5905533391 2767
    (.node 5771350951 149
    .empty
    .empty)
    .empty)
    (.node 5994135551 181
    .empty
    .empty))
    (.node 6173968291 66089
    (.node 6173967871 61129
    (.node 6157226527 12619
    .empty
    .empty)
    .empty)
    (.node 6174015487 3673
    .empty
    .empty)))

private def compositeTree178 : CompositeWitnessTree :=
  (.node 6307454143 149
    (.node 6204813311 61
    (.node 6204637183 3449
    (.node 6204460543 103
    .empty
    .empty)
    .empty)
    (.node 6307078111 59
    (.node 6250594303 53197
    .empty
    .empty)
    .empty))
    (.node 6392111071 131
    (.node 6391332911 53
    (.node 6308225023 577
    .empty
    .empty)
    .empty)
    (.node 6417547231 2879
    .empty
    .empty)))

private def compositeTree179 : CompositeWitnessTree :=
  (.node 6442400023 193
    (.node 6425673343 5179
    (.node 6425655343 193
    (.node 6418321453 271
    .empty
    .empty)
    .empty)
    (.node 6441664511 30431
    (.node 6441658351 3109
    .empty
    .empty)
    .empty))
    (.node 6442450943 101
    (.node 6442438271 59
    (.node 6442400057 13789
    .empty
    .empty)
    .empty)
    (.node 6581492647 16223
    .empty
    .empty)))

private def compositeTree180 : CompositeWitnessTree :=
  (.node 6713206783 3391
    (.node 6657802783 631
    (.node 6620994007 401
    (.node 6582255583 48341
    .empty
    .empty)
    .empty)
    (.node 6671094421 103
    (.node 6670703581 839
    .empty
    .empty)
    .empty))
    (.node 6857817853 3089
    (.node 6736052047 149
    (.node 6721880653 10867
    .empty
    .empty)
    .empty)
    (.node 6892093951 107
    .empty
    .empty)))

private def compositeTree181 : CompositeWitnessTree :=
  (.node 6979268503 3313
    (.node 6950711101 2281
    (.node 6911688703 25097
    (.node 6911368063 53
    .empty
    .empty)
    .empty)
    (.node 6967855393 12659
    .empty
    .empty))
    (.node 7015458943 97
    (.node 7012781023 277
    (.node 6982095583 7741
    .empty
    .empty)
    .empty)
    (.node 7021750303 59
    .empty
    .empty)))

private def compositeTree182 : CompositeWitnessTree :=
  (.node 7117586431 821
    (.node 7062803863 373
    (.node 7062506161 30931
    (.node 7046709247 64499
    .empty
    .empty)
    .empty)
    (.node 7063668223 139
    (.node 7063499263 53
    .empty
    .empty)
    .empty))
    (.node 7328424967 79
    (.node 7303690423 107
    (.node 7119306751 36709
    .empty
    .empty)
    .empty)
    (.node 7374329491 109
    .empty
    .empty)))

private def compositeTree183 : CompositeWitnessTree :=
  (.node 7884205561 2243
    (.node 7448551423 73
    (.node 7448131967 157
    (.node 7430594623 63421
    .empty
    .empty)
    .empty)
    (.node 7884205543 2383
    (.node 7449062591 2309
    .empty
    .empty)
    .empty))
    (.node 7929351007 131
    (.node 7928481031 7873
    (.node 7884234751 317
    .empty
    .empty)
    .empty)
    (.node 7929595903 631
    .empty
    .empty)))

private def compositeTree184 : CompositeWitnessTree :=
  (.node 8262516727 103
    (.node 7991148511 53
    (.node 7990673407 809
    (.node 7989734461 15299
    .empty
    .empty)
    .empty)
    (.node 8052856687 26177
    (.node 7992208381 59
    .empty
    .empty)
    .empty))
    (.node 8397710071 59
    (.node 8294825983 173
    (.node 8272273951 157
    .empty
    .empty)
    .empty)
    (.node 8462469247 97
    .empty
    .empty)))

private def compositeTree185 : CompositeWitnessTree :=
  (.node 8589410131 13921
    (.node 8588296201 61
    (.node 8521777213 821
    (.node 8521265023 191
    .empty
    .empty)
    .empty)
    (.node 8588869633 1447
    .empty
    .empty))
    (.node 8655100543 179
    (.node 8634411007 179
    (.node 8589868927 761
    .empty
    .empty)
    .empty)
    (.node 8655634087 23209
    .empty
    .empty)))

private def compositeTree186 : CompositeWitnessTree :=
  (.node 6204331711 10979
    (.node 4915661857 587
    (.node 4352966623 83
    (.node 4293920207 40093
    compositeTree170
    compositeTree171)
    (.node 4644121087 2953
    compositeTree172
    compositeTree173))
    (.node 5183766527 46337
    (.node 4954652671 937
    compositeTree174
    compositeTree175)
    (.node 5771345791 677
    compositeTree176
    compositeTree177)))
    (.node 7023046321 397
    (.node 6582255103 7481
    (.node 6417743743 163
    compositeTree178
    compositeTree179)
    (.node 6903824383 113
    compositeTree180
    compositeTree181))
    (.node 7959936997 419
    (.node 7390099967 83
    compositeTree182
    compositeTree183)
    (.node 8521264897 3079
    compositeTree184
    compositeTree185))))

private def compositeTree187 : CompositeWitnessTree :=
  (.node 9233943643 163
    (.node 9075331261 257
    (.node 9062100247 839
    (.node 9061924111 83063
    .empty
    .empty)
    .empty)
    (.node 9163702271 1367
    (.node 9163654561 59
    .empty
    .empty)
    .empty))
    (.node 9236905471 21193
    (.node 9235857151 3851
    (.node 9234808831 83
    .empty
    .empty)
    .empty)
    (.node 9285894271 449
    .empty
    .empty)))

private def compositeTree188 : CompositeWitnessTree :=
  (.node 9594994621 9293
    (.node 9376753663 71
    (.node 9288286207 61
    (.node 9287581663 307
    .empty
    .empty)
    .empty)
    (.node 9580846591 1201
    (.node 9520553983 48299
    .empty
    .empty)
    .empty))
    (.node 9720817663 149
    (.node 9595445767 1229
    (.node 9594994687 97
    .empty
    .empty)
    .empty)
    (.node 9720823711 14071
    .empty
    .empty)))

private def compositeTree189 : CompositeWitnessTree :=
  (.node 9848137087 367
    (.node 9797816761 383
    (.node 9796100023 73
    (.node 9721347841 157
    .empty
    .empty)
    .empty)
    (.node 9831879751 89
    (.node 9797894143 277
    .empty
    .empty)
    .empty))
    (.node 9854119927 83857
    (.node 9854117887 173
    (.node 9852944383 53
    .empty
    .empty)
    .empty)
    (.node 9854124031 223
    .empty
    .empty)))

private def compositeTree190 : CompositeWitnessTree :=
  (.node 9921479863 67
    (.node 9858112063 73
    (.node 9858008893 3343
    (.node 9854517247 26489
    .empty
    .empty)
    .empty)
    (.node 9883795423 227
    .empty
    .empty))
    (.node 9932083423 59
    (.node 9932033431 1759
    (.node 9930292951 71
    .empty
    .empty)
    .empty)
    (.node 9932083453 53
    .empty
    .empty)))

private def compositeTree191 : CompositeWitnessTree :=
  (.node 10368188407 8297
    (.node 10200547327 109
    (.node 10007812063 223
    (.node 10005446623 233
    .empty
    .empty)
    .empty)
    (.node 10368187903 2833
    (.node 10259937283 157
    .empty
    .empty)
    .empty))
    (.node 10595501743 19717
    (.node 10441613311 431
    (.node 10368306271 853
    .empty
    .empty)
    .empty)
    (.node 10654538623 139
    .empty
    .empty)))

private def compositeTree192 : CompositeWitnessTree :=
  (.node 11450453983 277
    (.node 10943717503 541
    (.node 10840782361 107
    (.node 10738171903 887
    .empty
    .empty)
    .empty)
    (.node 11028976897 137
    (.node 11026999447 239
    .empty
    .empty)
    .empty))
    (.node 11457623647 149
    (.node 11452459351 173
    (.node 11450454013 139
    .empty
    .empty)
    .empty)
    (.node 11538514303 66697
    .empty
    .empty)))

private def compositeTree193 : CompositeWitnessTree :=
  (.node 11988269053 6529
    (.node 11542636543 5527
    (.node 11541299071 5647
    (.node 11540611063 58099
    .empty
    .empty)
    .empty)
    (.node 11894610703 1697
    (.node 11868148861 53
    .empty
    .empty)
    .empty))
    (.node 12313334023 739
    (.node 12312961567 79
    (.node 12218269663 3529
    .empty
    .empty)
    .empty)
    (.node 12314441311 3041
    .empty
    .empty)))

private def compositeTree194 : CompositeWitnessTree :=
  (.node 12409793287 45427
    (.node 12348007423 353
    (.node 12347899903 769
    (.node 12338088991 1063
    .empty
    .empty)
    .empty)
    (.node 12408334591 42509
    .empty
    .empty))
    (.node 12579044641 103
    (.node 12578857471 97
    (.node 12409837303 151
    .empty
    .empty)
    .empty)
    (.node 12616370167 139
    .empty
    .empty)))

private def compositeTree195 : CompositeWitnessTree :=
  (.node 12882542207 59
    (.node 12851216383 97973
    (.node 12849705151 53
    (.node 12836667391 21227
    .empty
    .empty)
    .empty)
    (.node 12882010111 109
    (.node 12851346943 569
    .empty
    .empty)
    .empty))
    (.node 12883263487 55163
    (.node 12883259383 367
    (.node 12882804223 229
    .empty
    .empty)
    .empty)
    (.node 12883309567 163
    .empty
    .empty)))

private def compositeTree196 : CompositeWitnessTree :=
  (.node 12884865023 84067
    (.node 12884800111 293
    (.node 12884800063 2837
    (.node 12883329023 1237
    .empty
    .empty)
    .empty)
    (.node 12884803367 6203
    (.node 12884800127 97
    .empty
    .empty)
    .empty))
    (.node 13164511231 59
    (.node 13162723207 11621
    (.node 12884901881 109
    .empty
    .empty)
    .empty)
    (.node 13343817727 8219
    .empty
    .empty)))

private def compositeTree197 : CompositeWitnessTree :=
  (.node 13807622431 97
    (.node 13715382271 229
    (.node 13706952703 101
    (.node 13472065903 89
    .empty
    .empty)
    .empty)
    (.node 13792817473 131
    (.node 13716357631 24821
    .empty
    .empty)
    .empty))
    (.node 13823351041 647
    (.node 13822736383 7879
    (.node 13821067607 149
    .empty
    .empty)
    .empty)
    (.node 13824386431 88747
    .empty
    .empty)))

private def compositeTree198 : CompositeWitnessTree :=
  (.node 14043500671 113
    (.node 13958536183 167
    (.node 13956087391 109
    (.node 13901422207 97
    .empty
    .empty)
    .empty)
    (.node 13958643583 421
    .empty
    .empty))
    (.node 14165297407 37139
    (.node 14125119487 331
    (.node 14121434311 71
    .empty
    .empty)
    .empty)
    (.node 14165301823 1493
    .empty
    .empty)))

private def compositeTree199 : CompositeWitnessTree :=
  (.node 14863944191 137
    (.node 14563794943 5279
    (.node 14348223391 257
    (.node 14238482431 223
    .empty
    .empty)
    .empty)
    (.node 14640478207 149
    (.node 14607380863 3023
    .empty
    .empty)
    .empty))
    (.node 15313789087 1493
    (.node 14898167807 7237
    (.node 14896268671 71
    .empty
    .empty)
    .empty)
    (.node 15768411103 2437
    .empty
    .empty)))

private def compositeTree200 : CompositeWitnessTree :=
  (.node 15983273983 5693
    (.node 15982395391 127
    (.node 15981316333 103
    (.node 15979468927 61
    .empty
    .empty)
    .empty)
    (.node 15982538647 127
    .empty
    .empty))
    (.node 16546168831 73
    (.node 16525033471 463
    (.node 16106444447 101
    .empty
    .empty)
    .empty)
    (.node 16547451607 104347
    .empty
    .empty)))

private def compositeTree201 : CompositeWitnessTree :=
  (.node 17175680831 11887
    (.node 17045517343 131
    (.node 17043554431 331
    (.node 17043505663 251
    .empty
    .empty)
    .empty)
    (.node 17175680503 71
    (.node 17045521153 61
    .empty
    .empty)
    .empty))
    (.node 17177640967 67
    (.node 17176690693 263
    (.node 17175687167 5923
    .empty
    .empty)
    .empty)
    (.node 17177673727 73
    .empty
    .empty)))

private def compositeTree202 : CompositeWitnessTree :=
  (.node 17310654511 79
    (.node 17244552991 859
    (.node 17195462527 383
    (.node 17179738111 61
    .empty
    .empty)
    .empty)
    (.node 17265684511 5591
    .empty
    .empty))
    (.node 17313554431 101
    (.node 17313554143 38543
    (.node 17311257661 431
    .empty
    .empty)
    .empty)
    (.node 17313824767 53
    .empty
    .empty)))

private def compositeTree203 : CompositeWitnessTree :=
  (.node 12784238591 149
    (.node 9991880671 1657
    (.node 9720823807 3011
    (.node 9286596607 283
    compositeTree187
    compositeTree188)
    (.node 9854489053 103
    compositeTree189
    compositeTree190))
    (.node 11540594437 59393
    (.node 10737627253 13331
    compositeTree191
    compositeTree192)
    (.node 12314452321 53
    compositeTree193
    compositeTree194)))
    (.node 14236820341 21157
    (.node 13443761311 1091
    (.node 12883329013 101
    compositeTree195
    compositeTree196)
    (.node 13824425983 19571
    compositeTree197
    compositeTree198))
    (.node 17043473143 193
    (.node 15858701941 1171
    compositeTree199
    compositeTree200)
    (.node 17179737823 59
    compositeTree201
    compositeTree202))))

private def compositeTree204 : CompositeWitnessTree :=
  (.node 18473759113 83
    (.node 18152943607 65437
    (.node 17984651263 1187
    (.node 17411865607 653
    .empty
    .empty)
    .empty)
    (.node 18471691327 103
    (.node 18428090143 73
    .empty
    .empty)
    .empty))
    (.node 18576572071 37831
    (.node 18573197311 463
    (.node 18569796457 1171
    .empty
    .empty)
    .empty)
    (.node 18754610983 10909
    .empty
    .empty)))

private def compositeTree205 : CompositeWitnessTree :=
  (.node 19706552407 241
    (.node 19441647487 3911
    (.node 19441639423 241
    (.node 19187537041 223
    .empty
    .empty)
    .empty)
    (.node 19593635077 5399
    (.node 19593321463 449
    .empty
    .empty)
    .empty))
    (.node 19818593791 251
    (.node 19818516727 89273
    (.node 19708510207 281
    .empty
    .empty)
    .empty)
    (.node 19818594247 349
    .empty
    .empty)))

private def compositeTree206 : CompositeWitnessTree :=
  (.node 20085148687 409
    (.node 20010893311 971
    (.node 19983761407 131
    (.node 19872401407 4973
    .empty
    .empty)
    .empty)
    (.node 20017998463 271
    (.node 20015624191 38327
    .empty
    .empty)
    .empty))
    (.node 20736524287 43013
    (.node 20731892107 107
    (.node 20705705983 61
    .empty
    .empty)
    .empty)
    (.node 21393342463 53
    .empty
    .empty)))

private def compositeTree207 : CompositeWitnessTree :=
  (.node 23078305303 59
    (.node 22900915711 79
    (.node 22900903933 27793
    (.node 22824925183 379
    .empty
    .empty)
    .empty)
    (.node 22908808063 97
    .empty
    .empty))
    (.node 23622139507 173
    (.node 23622133567 1987
    (.node 23078404357 557
    .empty
    .empty)
    .empty)
    (.node 24595205143 2351
    .empty
    .empty)))

private def compositeTree208 : CompositeWitnessTree :=
  (.node 25565317423 311
    (.node 24695611393 7949
    (.node 24692905981 733
    (.node 24679237663 53173
    .empty
    .empty)
    .empty)
    (.node 24722747143 26849
    (.node 24695866903 401
    .empty
    .empty)
    .empty))
    (.node 25568477177 839
    (.node 25565331647 79
    (.node 25565331641 2389
    .empty
    .empty)
    .empty)
    (.node 25670188927 461
    .empty
    .empty)))

private def compositeTree209 : CompositeWitnessTree :=
  (.node 25769601023 4241
    (.node 25766518783 89
    (.node 25765412887 277
    (.node 25702694911 29959
    .empty
    .empty)
    .empty)
    (.node 25769601007 139
    (.node 25766633471 181
    .empty
    .empty)
    .empty))
    (.node 26322310381 135617
    (.node 26322235063 96289
    (.node 25769754613 10667
    .empty
    .empty)
    .empty)
    (.node 26325446431 117353
    .empty
    .empty)))

private def compositeTree210 : CompositeWitnessTree :=
  (.node 26944131763 479
    (.node 26483305087 71
    (.node 26479138303 9377
    (.node 26330267647 67477
    .empty
    .empty)
    .empty)
    (.node 26944131223 433
    (.node 26687635423 53
    .empty
    .empty)
    .empty))
    (.node 27917072383 647
    (.node 27864000013 3229
    (.node 27645476863 53
    .empty
    .empty)
    .empty)
    (.node 28146796543 1319
    .empty
    .empty)))

private def compositeTree211 : CompositeWitnessTree :=
  (.node 28477227007 61
    (.node 28470345727 5693
    (.node 28311357313 499
    (.node 28254748597 107
    .empty
    .empty)
    .empty)
    (.node 28477145533 80683
    .empty
    .empty))
    (.node 28697678311 269
    (.node 28554919807 367
    (.node 28554518527 191
    .empty
    .empty)
    .empty)
    (.node 29725567231 71
    .empty
    .empty)))

private def compositeTree212 : CompositeWitnessTree :=
  (.node 31711964341 311
    (.node 29796269311 401
    (.node 29792527823 101
    (.node 29788750213 191
    .empty
    .empty)
    .empty)
    (.node 31536822271 137
    (.node 30788351521 107
    .empty
    .empty)
    .empty))
    (.node 33088298071 1103
    (.node 32830609633 67
    (.node 31968833023 35797
    .empty
    .empty)
    .empty)
    (.node 33089095807 1607
    .empty
    .empty)))

private def compositeTree213 : CompositeWitnessTree :=
  (.node 34359670783 33773
    (.node 34353184807 89519
    (.node 34351361663 109
    (.node 33178951711 719
    .empty
    .empty)
    .empty)
    (.node 34355412991 131
    (.node 34355281951 53
    .empty
    .empty)
    .empty))
    (.node 34622515327 100769
    (.node 34621620223 47857
    (.node 34594095103 103
    .empty
    .empty)
    .empty)
    (.node 34627649527 2791
    .empty
    .empty)))

private def compositeTree214 : CompositeWitnessTree :=
  (.node 36854075263 127
    (.node 36305887231 677
    (.node 36305608693 61
    (.node 36247652383 32233
    .empty
    .empty)
    .empty)
    (.node 36654808831 131
    (.node 36305895421 1091
    .empty
    .empty)
    .empty))
    (.node 36938867087 59
    (.node 36938116297 4591
    (.node 36860766847 139
    .empty
    .empty)
    .empty)
    (.node 36939231103 709
    .empty
    .empty)))

private def compositeTree215 : CompositeWitnessTree :=
  (.node 37513559737 337
    (.node 36946854913 997
    (.node 36943429631 101
    (.node 36943428607 307
    .empty
    .empty)
    .empty)
    (.node 37148608711 71
    .empty
    .empty))
    (.node 38363475967 673
    (.node 38363162953 653
    (.node 38016991231 337
    .empty
    .empty)
    .empty)
    (.node 38379423793 114613
    .empty
    .empty)))

private def compositeTree216 : CompositeWitnessTree :=
  (.node 39411482623 653
    (.node 39191267047 101
    (.node 39184399207 167
    (.node 38885391367 373
    .empty
    .empty)
    .empty)
    (.node 39191464447 71
    (.node 39191276983 24109
    .empty
    .empty)
    .empty))
    (.node 39417012223 383
    (.node 39416479741 4937
    (.node 39416471551 59
    .empty
    .empty)
    .empty)
    (.node 39432445951 991
    .empty
    .empty)))

private def compositeTree217 : CompositeWitnessTree :=
  (.node 39927204607 9397
    (.node 39723446143 10837
    (.node 39723444223 8627
    (.node 39637220641 59
    .empty
    .empty)
    .empty)
    (.node 39728369341 229
    (.node 39728144383 107
    .empty
    .empty)
    .empty))
    (.node 40018640383 1039
    (.node 39943778117 181
    (.node 39939446017 59
    .empty
    .empty)
    .empty)
    (.node 40170297367 53
    .empty
    .empty)))

private def compositeTree218 : CompositeWitnessTree :=
  (.node 42784661287 2027
    (.node 41469083647 73
    (.node 41362110721 71249
    (.node 40801868287 104347
    .empty
    .empty)
    .empty)
    (.node 42617118727 131
    (.node 42381732857 97
    .empty
    .empty)
    .empty))
    (.node 45471276511 131
    (.node 45459666001 347
    (.node 43363130623 17729
    .empty
    .empty)
    .empty)
    (.node 45810120703 2111
    .empty
    .empty)))

private def compositeTree219 : CompositeWitnessTree :=
  (.node 47956074241 83
    (.node 46170545401 7253
    (.node 46170533791 53
    (.node 46162509823 857
    .empty
    .empty)
    .empty)
    (.node 47953076221 80953
    .empty
    .empty))
    (.node 49257518623 59
    (.node 49248886783 2131
    (.node 49181788741 787
    .empty
    .empty)
    .empty)
    (.node 49257765247 4889
    .empty
    .empty)))

private def compositeTree220 : CompositeWitnessTree :=
  (.node 29727888383 151
    (.node 24624442657 44917
    (.node 19859380591 439
    (.node 18756779911 599
    compositeTree204
    compositeTree205)
    (.node 21681565267 113
    compositeTree206
    compositeTree207))
    (.node 26330267581 73
    (.node 25671135103 73613
    compositeTree208
    compositeTree209)
    (.node 28251736333 107
    compositeTree210
    compositeTree211)))
    (.node 38379978487 101
    (.node 35097933823 89
    (.node 33095155711 149
    compositeTree212
    compositeTree213)
    (.node 36943347421 149
    compositeTree214
    compositeTree215))
    (.node 40488196663 73
    (.node 39637188511 101
    compositeTree216
    compositeTree217)
    (.node 45830319217 79
    compositeTree218
    compositeTree219))))

private def compositeTree221 : CompositeWitnessTree :=
  (.node 50316178567 4091
    (.node 49385811967 607
    (.node 49383078463 109819
    (.node 49358563327 223
    .empty
    .empty)
    .empty)
    (.node 49633338367 182239
    (.node 49391733823 107
    .empty
    .empty)
    .empty))
    (.node 51395976703 233
    (.node 51136552031 751
    (.node 50465865727 190759
    .empty
    .empty)
    .empty)
    (.node 51528039421 36857
    .empty
    .empty)))

private def compositeTree222 : CompositeWitnessTree :=
  (.node 51539202047 73061
    (.node 51533266937 5051
    (.node 51533242363 149
    (.node 51533053951 283
    .empty
    .empty)
    .empty)
    (.node 51539202031 211
    (.node 51533266943 93893
    .empty
    .empty)
    .empty))
    (.node 51539492863 1487
    (.node 51539213567 119653
    (.node 51539213471 383
    .empty
    .empty)
    .empty)
    (.node 51539509247 211
    .empty
    .empty)))

private def compositeTree223 : CompositeWitnessTree :=
  (.node 54865430527 1291
    (.node 53881634047 210601
    (.node 53375270911 349
    (.node 52658044927 107
    .empty
    .empty)
    .empty)
    (.node 54862544887 43133
    (.node 54817771543 149
    .empty
    .empty)
    .empty))
    (.node 55293404167 27617
    (.node 55286680837 79
    (.node 55136749567 4507
    .empty
    .empty)
    .empty)
    (.node 55297281223 113
    .empty
    .empty)))

private def compositeTree224 : CompositeWitnessTree :=
  (.node 55834574821 67
    (.node 55720646143 71
    (.node 55719579647 601
    (.node 55719579263 593
    .empty
    .empty)
    .empty)
    (.node 55827679231 213589
    .empty
    .empty))
    (.node 56507992063 139
    (.node 56507982367 59
    (.node 56123671447 97
    .empty
    .empty)
    .empty)
    (.node 56953929727 487
    .empty
    .empty)))

private def compositeTree225 : CompositeWitnessTree :=
  (.node 61572652831 271
    (.node 59444756863 313
    (.node 59126800351 131
    (.node 58561912831 199
    .empty
    .empty)
    .empty)
    (.node 59592671101 151
    (.node 59579295583 167
    .empty
    .empty)
    .empty))
    (.node 64429029871 181
    (.node 63436466503 421
    (.node 63073941901 113
    .empty
    .empty)
    .empty)
    (.node 65661185503 20549
    .empty
    .empty)))

private def compositeTree226 : CompositeWitnessTree :=
  (.node 68706369631 139
    (.node 66190180351 421
    (.node 66184675327 53
    (.node 66178284511 227
    .empty
    .empty)
    .empty)
    (.node 66646175191 127
    (.node 66370154623 337
    .empty
    .empty)
    .empty))
    (.node 68984551423 643
    (.node 68719345663 20897
    (.node 68710563871 373
    .empty
    .empty)
    .empty)
    (.node 69062738047 1783
    .empty
    .empty)))

private def compositeTree227 : CompositeWitnessTree :=
  (.node 69647462431 102539
    (.node 69254118403 59
    (.node 69243676687 409
    (.node 69243610651 317
    .empty
    .empty)
    .empty)
    (.node 69256337407 137
    (.node 69254217727 127
    .empty
    .empty)
    .empty))
    (.node 72610742263 283
    (.node 71925432703 32203
    (.node 71376291967 61
    .empty
    .empty)
    .empty)
    (.node 72611773951 1999
    .empty
    .empty)))

private def compositeTree228 : CompositeWitnessTree :=
  (.node 73876373503 245527
    (.node 73594040017 233
    (.node 73309616143 9173
    (.node 73296192751 647
    .empty
    .empty)
    .empty)
    (.node 73874832673 1153
    .empty
    .empty))
    (.node 73893709831 97
    (.node 73880434687 61
    (.node 73877728303 157
    .empty
    .empty)
    .empty)
    (.node 73895247871 2711
    .empty
    .empty)))

private def compositeTree229 : CompositeWitnessTree :=
  (.node 79274369023 13841
    (.node 78824342353 11987
    (.node 78383151103 101
    (.node 77766589951 5333
    .empty
    .empty)
    .empty)
    (.node 78832992253 8641
    (.node 78824401153 503
    .empty
    .empty)
    .empty))
    (.node 79437008257 61
    (.node 79274377183 122131
    (.node 79274376991 71
    .empty
    .empty)
    .empty)
    (.node 79489605631 7193
    .empty
    .empty)))

private def compositeTree230 : CompositeWitnessTree :=
  (.node 91620245503 59
    (.node 85234237447 18223
    (.node 82946097151 673
    (.node 82933054663 857
    .empty
    .empty)
    .empty)
    (.node 86726261071 93179
    (.node 85420031491 449
    .empty
    .empty)
    .empty))
    (.node 92330522623 103
    (.node 92324843551 349
    (.node 91653231541 191
    .empty
    .empty)
    .empty)
    (.node 92341615231 53
    .empty
    .empty)))

private def compositeTree231 : CompositeWitnessTree :=
  (.node 98507141911 9857
    (.node 95906168431 4723
    (.node 94489280467 71719
    (.node 94489280383 53
    .empty
    .empty)
    .empty)
    (.node 98503692541 229
    (.node 95906168447 103
    .empty
    .empty)
    .empty))
    (.node 98705088511 739
    (.node 98704711933 653
    (.node 98515624447 2383
    .empty
    .empty)
    .empty)
    (.node 98717130751 113
    .empty
    .empty)))

private def compositeTree232 : CompositeWitnessTree :=
  (.node 100931538943 79
    (.node 100930961311 11927
    (.node 100913250301 54181
    (.node 99828643903 359
    .empty
    .empty)
    .empty)
    (.node 100930961407 109
    .empty
    .empty))
    (.node 102809970751 29959
    (.node 102791954431 173
    (.node 102680755711 3259
    .empty
    .empty)
    .empty)
    (.node 102810779647 77617
    .empty
    .empty)))

private def compositeTree233 : CompositeWitnessTree :=
  (.node 105316089511 67
    (.node 103066632127 79
    (.node 103066533887 233
    (.node 103062437887 797
    .empty
    .empty)
    .empty)
    (.node 103079215103 53
    (.node 103078404031 1531
    .empty
    .empty)
    .empty))
    (.node 106730995213 52727
    (.node 106505579281 1823
    (.node 105935904127 19507
    .empty
    .empty)
    .empty)
    (.node 106750803967 661
    .empty
    .empty)))

private def compositeTree234 : CompositeWitnessTree :=
  (.node 110581274623 191
    (.node 109731381247 273073
    (.node 109711288831 83
    (.node 107763268051 230081
    .empty
    .empty)
    .empty)
    (.node 110568540847 109
    .empty
    .empty))
    (.node 111668271103 461
    (.node 111439159291 53
    (.node 110594883583 97
    .empty
    .empty)
    .empty)
    (.node 111713518087 71261
    .empty
    .empty)))

private def compositeTree235 : CompositeWitnessTree :=
  (.node 119158591093 1913
    (.node 114790709941 349
    (.node 113322355711 6689
    (.node 113322343843 53
    .empty
    .empty)
    .empty)
    (.node 118253600767 80909
    (.node 117989271871 70373
    .empty
    .empty)
    .empty))
    (.node 126147288991 653
    (.node 123153406087 499
    (.node 119185077247 208213
    .empty
    .empty)
    .empty)
    (.node 126147289087 163
    .empty
    .empty)))

private def compositeTree236 : CompositeWitnessTree :=
  (.node 132364461727 59
    (.node 132356383231 167
    (.node 128845707007 41357
    (.node 127875334141 641
    .empty
    .empty)
    .empty)
    (.node 132356569087 139
    .empty
    .empty))
    (.node 132380557303 79
    (.node 132380244103 46811
    (.node 132369342463 79
    .empty
    .empty)
    .empty)
    (.node 136340238367 210437
    .empty
    .empty)))

private def compositeTree237 : CompositeWitnessTree :=
  (.node 75932617087 331
    (.node 57883705471 6971
    (.node 51539607527 1667
    (.node 51530825791 113
    compositeTree221
    compositeTree222)
    (.node 55297595167 2081
    compositeTree223
    compositeTree224))
    (.node 69063398407 79
    (.node 66100133887 2129
    compositeTree225
    compositeTree226)
    (.node 72611790847 61
    compositeTree227
    compositeTree228)))
    (.node 103061651551 109
    (.node 94489010131 80513
    (.node 82812397783 161411
    compositeTree229
    compositeTree230)
    (.node 98784053503 79
    compositeTree231
    compositeTree232))
    (.node 113015988223 107
    (.node 106787784127 89
    compositeTree233
    compositeTree234)
    (.node 127358991967 163
    compositeTree235
    compositeTree236))))

private def compositeTree238 : CompositeWitnessTree :=
  (.node 137437642753 89
    (.node 137421127807 619
    (.node 137405497343 97
    (.node 137405497331 151
    .empty
    .empty)
    .empty)
    (.node 137421914143 7817
    (.node 137421651967 28627
    .empty
    .empty)
    .empty))
    (.node 145223548927 503
    (.node 138490145407 2953
    (.node 137438953471 223
    .empty
    .empty)
    .empty)
    (.node 147443067391 71
    .empty
    .empty)))

private def compositeTree239 : CompositeWitnessTree :=
  (.node 151865234167 84463
    (.node 147790486903 79
    (.node 147772551461 3511
    (.node 147760873471 1091
    .empty
    .empty)
    .empty)
    (.node 148612287013 71
    (.node 148585544671 89527
    .empty
    .empty)
    .empty))
    (.node 156730170391 16139
    (.node 155541565471 89
    (.node 153453903871 409
    .empty
    .empty)
    .empty)
    (.node 156737596831 331691
    .empty
    .empty)))

private def compositeTree240 : CompositeWitnessTree :=
  (.node 158529504967 941
    (.node 157665886207 2887
    (.node 157647110143 71
    (.node 156765857791 127
    .empty
    .empty)
    .empty)
    (.node 157665918967 619
    (.node 157665918847 9377
    .empty
    .empty)
    .empty))
    (.node 158912574871 6607
    (.node 158548882567 653
    (.node 158548754173 110023
    .empty
    .empty)
    .empty)
    (.node 158913335221 367
    .empty
    .empty)))

private def compositeTree241 : CompositeWitnessTree :=
  (.node 164158916413 9173
    (.node 159757784071 181
    (.node 159708818431 9007
    (.node 158913789877 198571
    .empty
    .empty)
    .empty)
    (.node 160124993023 67
    .empty
    .empty))
    (.node 170472617983 103
    (.node 165878739043 241
    (.node 164158996543 2153
    .empty
    .empty)
    .empty)
    (.node 184649676097 99089
    .empty
    .empty)))

private def compositeTree242 : CompositeWitnessTree :=
  (.node 197007570943 2663
    (.node 191788711423 373
    (.node 188977068541 347
    (.node 184683241471 97
    .empty
    .empty)
    .empty)
    (.node 196738888831 1759
    (.node 195491790847 1801
    .empty
    .empty)
    .empty))
    (.node 197409047293 109
    (.node 197031060991 173
    (.node 197014471711 28961
    .empty
    .empty)
    .empty)
    (.node 197433713023 179
    .empty
    .empty)))

private def compositeTree243 : CompositeWitnessTree :=
  (.node 206132953087 2237
    (.node 206124482623 131
    (.node 204547817423 179
    (.node 201264714271 28547
    .empty
    .empty)
    .empty)
    (.node 206124873727 167
    (.node 206124867583 223211
    .empty
    .empty)
    .empty))
    (.node 210642140671 1213
    (.node 206156854271 103
    (.node 206156808191 1151
    .empty
    .empty)
    .empty)
    (.node 211373459893 16693
    .empty
    .empty)))

private def compositeTree244 : CompositeWitnessTree :=
  (.node 225174372223 20333
    (.node 221163603967 3259
    (.node 213501083647 211
    (.node 213461990431 21821
    .empty
    .empty)
    .empty)
    (.node 224494685791 44843
    (.node 221189128183 304961
    .empty
    .empty)
    .empty))
    (.node 226031975713 347
    (.node 226031929471 139
    (.node 225942948991 79
    .empty
    .empty)
    .empty)
    (.node 227787692113 3217
    .empty
    .empty)))

private def compositeTree245 : CompositeWitnessTree :=
  (.node 262644882943 72221
    (.node 255718326271 139
    (.node 237705734143 42293
    (.node 233718093823 223
    .empty
    .empty)
    .empty)
    (.node 255750668287 281
    .empty
    .empty))
    (.node 274827567103 677
    (.node 274810994663 7681
    (.node 264761114623 15731
    .empty
    .empty)
    .empty)
    (.node 274875736063 79
    .empty
    .empty)))

private def compositeTree246 : CompositeWitnessTree :=
  (.node 289981594621 257
    (.node 276752758783 197
    (.node 276301151743 571
    (.node 276253593631 2663
    .empty
    .empty)
    .empty)
    (.node 276991541251 107
    (.node 276980301823 58271
    .empty
    .empty)
    .empty))
    (.node 295580991487 773
    (.node 295580145823 35023
    (.node 293184771007 79
    .empty
    .empty)
    .empty)
    (.node 297171091453 128291
    .empty
    .empty)))

private def compositeTree247 : CompositeWitnessTree :=
  (.node 317486969983 1627
    (.node 315272441863 443
    (.node 313531715437 7949
    (.node 313493143423 2153
    .empty
    .empty)
    .empty)
    (.node 317097507967 73
    (.node 315459510271 1277
    .empty
    .empty)
    .empty))
    (.node 317958422527 11071
    (.node 317827579903 1439
    (.node 317788479487 15131
    .empty
    .empty)
    .empty)
    (.node 330918821887 131
    .empty
    .empty)))

private def compositeTree248 : CompositeWitnessTree :=
  (.node 383624673791 79
    (.node 369364281343 277
    (.node 369232446721 179
    (.node 366414659581 59
    .empty
    .empty)
    .empty)
    (.node 369460218263 101
    (.node 369364363903 1721
    .empty
    .empty)
    .empty))
    (.node 390981554077 406037
    (.node 390980598727 1543
    (.node 390933616981 223
    .empty
    .empty)
    .empty)
    (.node 390984630271 1237
    .empty
    .empty)))

private def compositeTree249 : CompositeWitnessTree :=
  (.node 403675578433 163
    (.node 394062497791 751
    (.node 394014770047 38047
    (.node 393523370263 113089
    .empty
    .empty)
    .empty)
    (.node 403653001207 8807
    .empty
    .empty))
    (.node 409095634847 373
    (.node 409095110653 89
    (.node 403723845247 2221
    .empty
    .empty)
    .empty)
    (.node 411243118591 59
    .empty
    .empty)))

private def compositeTree250 : CompositeWitnessTree :=
  (.node 446854072351 162709
    (.node 430121946391 647
    (.node 421284280831 1901
    (.node 412316073853 4903
    .empty
    .empty)
    .empty)
    (.node 444858177793 61
    (.node 442378268677 13291
    .empty
    .empty)
    .empty))
    (.node 476707684351 148303
    (.node 471761180353 389
    (.node 456878715967 103
    .empty
    .empty)
    .empty)
    (.node 476740308991 224131
    .empty
    .empty)))

private def compositeTree251 : CompositeWitnessTree :=
  (.node 529457347423 67
    (.node 511501328383 131
    (.node 507415041031 211
    (.node 492613624351 139
    .empty
    .empty)
    .empty)
    (.node 529453774021 9349
    (.node 511501336447 467
    .empty
    .empty)
    .empty))
    (.node 549751611391 18583
    (.node 549684510853 1451
    (.node 549655150591 18719
    .empty
    .empty)
    .empty)
    (.node 553505521663 6121
    .empty
    .empty)))

private def compositeTree252 : CompositeWitnessTree :=
  (.node 594450317311 367
    (.node 594342313777 173431
    (.node 580889739103 40357
    (.node 553960598143 67
    .empty
    .empty)
    .empty)
    (.node 594448134913 1489
    (.node 594377185663 17387
    .empty
    .empty)
    .empty))
    (.node 627063431167 18041
    (.node 614079655927 491
    (.node 607460936671 53
    .empty
    .empty)
    .empty)
    (.node 629236218823 109
    .empty
    .empty)))

private def compositeTree253 : CompositeWitnessTree :=
  (.node 635653340887 25469
    (.node 634195530271 72953
    (.node 630672326653 1291
    (.node 630672195583 107
    .empty
    .empty)
    .empty)
    (.node 635576655871 56671
    .empty
    .empty))
    (.node 732828925951 53
    (.node 727354656031 3229
    (.node 639480359191 67
    .empty
    .empty)
    .empty)
    (.node 738732261031 1543
    .empty
    .empty)))

private def compositeTree254 : CompositeWitnessTree :=
  (.node 274877120383 1511
    (.node 184682135167 1429
    (.node 156765068077 3571
    (.node 147752465191 367
    compositeTree238
    compositeTree239)
    (.node 158913335263 109
    compositeTree240
    compositeTree241))
    (.node 211825041943 97
    (.node 197543247871 2099
    compositeTree242
    compositeTree243)
    (.node 227817163537 7333
    compositeTree244
    compositeTree245)))
    (.node 412264300543 179
    (.node 366414462943 659
    (.node 313475193631 32423
    compositeTree246
    compositeTree247)
    (.node 393477777631 61
    compositeTree248
    compositeTree249))
    (.node 553959547051 370571
    (.node 492613392223 194101
    compositeTree250
    compositeTree251)
    (.node 630663675391 449
    compositeTree252
    compositeTree253))))

private def compositeTree255 : CompositeWitnessTree :=
  (.node 789637695487 70901
    (.node 781967163391 1097
    (.node 767249347583 197
    (.node 767249347453 220673
    .empty
    .empty)
    .empty)
    (.node 788120297983 89
    (.node 787987428847 59
    .empty
    .empty)
    .empty))
    (.node 790267741183 357611
    (.node 790129255423 1699
    (.node 789737111551 613
    .empty
    .empty)
    .empty)
    (.node 807447690463 401
    .empty
    .empty)))

private def compositeTree256 : CompositeWitnessTree :=
  (.node 824632147711 233
    (.node 824531877823 269
    (.node 824499494911 292661
    (.node 818190221311 149
    .empty
    .empty)
    .empty)
    (.node 824631885823 89
    (.node 824627232511 53
    .empty
    .empty)
    .empty))
    (.node 877800718303 433
    (.node 877800587263 71
    (.node 854358006583 521
    .empty
    .empty)
    .empty)
    (.node 882187993087 223
    .empty
    .empty)))

private def compositeTree257 : CompositeWitnessTree :=
  (.node 1022873305087 331
    (.node 898784043007 677
    (.node 884694466687 95189
    (.node 884654415871 311
    .empty
    .empty)
    .empty)
    (.node 985168238401 503
    (.node 898792177201 229
    .empty
    .empty)
    .empty))
    (.node 1099301914111 19427
    (.node 1090787483647 61
    (.node 1061726455807 331
    .empty
    .empty)
    .empty)
    (.node 1099371118591 1423
    .empty
    .empty)))

private def compositeTree258 : CompositeWitnessTree :=
  (.node 1227999253801 127
    (.node 1182323965951 269
    (.node 1181997287551 1321
    (.node 1177504640287 127
    .empty
    .empty)
    .empty)
    (.node 1188684357373 97613
    .empty
    .empty))
    (.node 1254120545791 383
    (.node 1253996232703 983
    (.node 1244265439231 109
    .empty
    .empty)
    .empty)
    (.node 1254126861751 491
    .empty
    .empty)))

private def compositeTree259 : CompositeWitnessTree :=
  (.node 1271307819007 61
    (.node 1268390034943 271
    (.node 1268390031871 61
    (.node 1261838040823 727241
    .empty
    .empty)
    .empty)
    (.node 1271300278111 2579
    (.node 1270997009707 6247
    .empty
    .empty)
    .empty))
    (.node 1563734467927 331
    (.node 1511828486143 149
    (.node 1323588368383 283
    .empty
    .empty)
    .empty)
    (.node 1563938521087 1811
    .empty
    .empty)))

private def compositeTree260 : CompositeWitnessTree :=
  (.node 1644972474367 571
    (.node 1588384108543 277
    (.node 1580345982847 59
    (.node 1576248487201 251
    .empty
    .empty)
    .empty)
    (.node 1644967768063 5171
    (.node 1642942398463 704303
    .empty
    .empty)
    .empty))
    (.node 1724429367007 227
    (.node 1708008669181 1511
    (.node 1694931525631 1049
    .empty
    .empty)
    .empty)
    (.node 1755702067423 67
    .empty
    .empty)))

private def compositeTree261 : CompositeWitnessTree :=
  (.node 2029660164127 181
    (.node 1892057612287 378823
    (.node 1891708641343 211663
    (.node 1769526493183 805061
    .empty
    .empty)
    .empty)
    (.node 2018356625407 90703
    (.node 1906829164543 553193
    .empty
    .empty)
    .empty))
    (.node 2117815096087 137
    (.node 2045998260223 70667
    (.node 2045596297951 38377
    .empty
    .empty)
    .empty)
    (.node 2118084877057 71
    .empty
    .empty)))

private def compositeTree262 : CompositeWitnessTree :=
  (.node 2207302738951 1051
    (.node 2199006478303 26627
    (.node 2198746431487 61
    (.node 2198740140823 24169
    .empty
    .empty)
    .empty)
    (.node 2199023255551 13367
    .empty
    .empty))
    (.node 2507801608183 67
    (.node 2364173975551 97
    (.node 2216136015871 93103
    .empty
    .empty)
    .empty)
    (.node 2542306623487 2539
    .empty
    .empty)))

private def compositeTree263 : CompositeWitnessTree :=
  (.node 3158948446207 33721
    (.node 3151949715391 53
    (.node 2931317276413 197
    (.node 2909418624127 31387
    .empty
    .empty)
    .empty)
    (.node 3152505995263 3557
    (.node 3152231547391 277
    .empty
    .empty)
    .empty))
    (.node 3415391846653 61
    (.node 3415391846623 281
    (.node 3220235428351 73
    .empty
    .empty)
    .empty)
    (.node 3416007565063 293
    .empty
    .empty)))

private def compositeTree264 : CompositeWitnessTree :=
  (.node 3805526056141 251
    (.node 3573405759487 53
    (.node 3539053051903 2441
    (.node 3440975571133 1306667
    .empty
    .empty)
    .empty)
    (.node 3747584613697 59
    (.node 3616511611423 73
    .empty
    .empty)
    .empty))
    (.node 4091216981503 16453
    (.node 4059262091263 102533
    (.node 4059254348833 251
    .empty
    .empty)
    .empty)
    (.node 4236138213121 3571
    .empty
    .empty)))

private def compositeTree265 : CompositeWitnessTree :=
  (.node 4710252180097 151
    (.node 4398012891133 4421
    (.node 4398012882943 2297
    (.node 4397509640191 503
    .empty
    .empty)
    .empty)
    (.node 4420818427903 53
    (.node 4398012956671 311
    .empty
    .empty)
    .empty))
    (.node 5045367941377 5813
    (.node 4729295863807 317771
    (.node 4729282333183 67189
    .empty
    .empty)
    .empty)
    (.node 5073560127487 863
    .empty
    .empty)))

private def compositeTree266 : CompositeWitnessTree :=
  (.node 6595996024831 1457891
    (.node 6254937871711 2207
    (.node 5863695448063 53
    (.node 5862634553311 863
    .empty
    .empty)
    .empty)
    (.node 6304993948807 659
    .empty
    .empty))
    (.node 8118508697671 1074299
    (.node 7551313841023 1531
    (.node 7149665157631 97
    .empty
    .empty)
    .empty)
    (.node 8182385191807 192601
    .empty
    .empty)))

private def compositeTree267 : CompositeWitnessTree :=
  (.node 9509477020447 131
    (.node 8796093022207 431
    (.node 8796023816191 20333
    (.node 8471325450751 7069
    .empty
    .empty)
    .empty)
    (.node 9509474859007 1297
    (.node 9455978300413 757
    .empty
    .empty)
    .empty))
    (.node 12608926189567 3067
    (.node 11727390900223 1875833
    (.node 9825274492927 107
    .empty
    .empty)
    .empty)
    (.node 12608950239103 719
    .empty
    .empty)))

private def compositeTree268 : CompositeWitnessTree :=
  (.node 15222104224567 73
    (.node 14114237088961 12853
    (.node 14044809396223 118163
    (.node 13157369775103 723263
    .empty
    .empty)
    .empty)
    (.node 14153620127743 241
    .empty
    .empty))
    (.node 20294240509951 239
    (.node 17592152489983 67
    (.node 17589832533073 958289
    .empty
    .empty)
    .empty)
    (.node 23636613791743 13997
    .empty
    .empty)))

private def compositeTree269 : CompositeWitnessTree :=
  (.node 40681813827583 59233
    (.node 33885301803007 83
    (.node 26319559589887 83
    (.node 25414145736703 34231
    .empty
    .empty)
    .empty)
    (.node 40681813704703 109
    (.node 39301097971711 2053
    .empty
    .empty)
    .empty))
    (.node 52767867551743 1889
    (.node 51676979396023 1591237
    (.node 50045800019143 199
    .empty
    .empty)
    .empty)
    (.node 52767966101503 225263
    .empty
    .empty)))

private def compositeTree270 : CompositeWitnessTree :=
  (.node 70368188432383 73523
    (.node 70355857178623 269
    (.node 67770603605983 89
    (.node 60872812232731 113
    .empty
    .empty)
    .empty)
    (.node 70359885807487 7129
    .empty
    .empty))
    (.node 211058849349631 16903
    (.node 161452115099647 32299
    (.node 140737488355327 2351
    .empty
    .empty)
    .empty)
    (.node 562949953421311 127
    .empty
    .empty)))

private def compositeTree271 : CompositeWitnessTree :=
  (.node 2542615637983 2741
    (.node 1254130449841 67
    (.node 884601257983 12959
    (.node 818087223427 139
    compositeTree255
    compositeTree256)
    (.node 1099411226623 229
    compositeTree257
    compositeTree258))
    (.node 1769513074711 59
    (.node 1576118779903 181
    compositeTree259
    compositeTree260)
    (.node 2198603795461 107
    compositeTree261
    compositeTree262)))
    (.node 8246125248511 131
    (.node 4397241073663 401
    (.node 3416017334263 40801
    compositeTree263
    compositeTree264)
    (.node 5454388930453 109
    compositeTree265
    compositeTree266))
    (.node 25268406255607 733
    (.node 12634203127807 7547
    compositeTree267
    compositeTree268)
    (.node 52767968174083 195479
    compositeTree269
    compositeTree270))))

private def compositeTree272 : CompositeWitnessTree :=
  (.node 991091743 4679
    (.node 48192901 137
    (.node 4886911 59
    (.node 845311 887
    compositeTree16
    compositeTree33)
    (.node 17998423 1619
    compositeTree50
    compositeTree67))
    (.node 230965243 103
    (.node 100651007 6761
    compositeTree84
    compositeTree101)
    (.node 518488063 1367
    compositeTree118
    compositeTree135)))
    (.node 17314084351 199
    (.node 3963943537 769
    (.node 1955555527 2683
    compositeTree152
    compositeTree169)
    (.node 8656777081 1699
    compositeTree186
    compositeTree203))
    (.node 136364168977 569
    (.node 49257809287 163
    compositeTree220
    compositeTree237)
    (.node 738732921853 78437
    compositeTree254
    compositeTree271))))

def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    CompositeWitnessTree.certifies v compositeTree272

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 61 && X.all (fun x => (x + 1) % c != 0))

/-- The open members of `y :: X` from those of `X`. -/
def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if y != 61 && (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The candidates of the window `[N, 2 * N - 1)`: for `3 ^ j` allowed by the ledger and `d` a product of
distinct open members of `X` with `3 ^ j * d ≤ N`, the only number `2 ^ i * 3 ^ j * d - 1` in `[N, 2 * N)`. -/
def candsA (O : List ℕ) (S N : ℕ) : List ℕ :=
  (((List.range 5).filter (fun j => (3 ^ j * S) % 3 ^ 5 != 0)).flatMap (fun j =>
    (subProdsLe (N / 3 ^ j) O).map (fun d =>
      2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

/-- The candidates of the state `X`. -/
def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA (opens X) (succProd X) N

/-- Membership in a list, as a computation on numerals. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

/-- A candidate that needs no attention: zero, certainly not prime, known, or excluded. -/
def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  v == 0 || comp v || memB v X || memB v Y

/-- The least member of a list, if any. -/
def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

/-- The least member of `l` that is not dead, with the members of `l` above it (the candidates are looked at in
increasing order, so that the expensive test `comp` is run on few of them). -/
def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

/-- The weight of `X` alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 243 * Pi) (244 * S)

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 5 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 5 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 5 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 5 == 0 then 3 else 4

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

def tailFloor (N : ℕ) : ℕ :=
  max N (if 524288 ≤ N then 2147483647
    else if 131072 ≤ N then 524287
    else if 8192 ≤ N then 131071
    else if 128 ≤ N then 8191
    else if 32 ≤ N then 127
    else if 8 ≤ N then 31
    else N)

private lemma le_tailFloor (N : ℕ) : N ≤ tailFloor N := le_max_left _ _

private theorem not_prime_of_numeric_divisor {p d : ℕ} (h1 : 1 < d) (h2 : d < p)
    (hd : d ∣ p) : ¬ p.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

set_option maxRecDepth 4096 in
private theorem mersenne_small : ∀ k : Fin 31,
    let p := (2 : ℕ)^k.val - 1
    p ∈ ({3,7,31,127,8191,131071,524287} : Finset ℕ) ∨ ¬p.Prime := by
  intro k
  fin_cases k
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr (not_prime_of_numeric_divisor (p := 15) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inl (by decide)
  · exact Or.inr (not_prime_of_numeric_divisor (p := 63) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inl (by decide)
  · exact Or.inr (not_prime_of_numeric_divisor (p := 255) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 511) (d := 7) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 1023) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 2047) (d := 23) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 4095) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inl (by decide)
  · exact Or.inr (not_prime_of_numeric_divisor (p := 16383) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 32767) (d := 7) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 65535) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inl (by decide)
  · exact Or.inr (not_prime_of_numeric_divisor (p := 262143) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inl (by decide)
  · exact Or.inr (not_prime_of_numeric_divisor (p := 1048575) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 2097151) (d := 7) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 4194303) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 8388607) (d := 47) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 16777215) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 33554431) (d := 31) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 67108863) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 134217727) (d := 7) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 268435455) (d := 3) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 536870911) (d := 233) (by decide) (by decide) (by decide))
  · exact Or.inr (not_prime_of_numeric_divisor (p := 1073741823) (d := 3) (by decide) (by decide) (by decide))

private theorem tailFloor_le_of_mersenne {N p : ℕ} (hp : p.Prime)
    (hN : N ≤ p) (hk : ∃ k : ℕ, p+1 = 2^k) : tailFloor N ≤ p := by
  obtain ⟨k, hk⟩ := hk
  have hclass : 2147483647 ≤ p ∨
      p ∈ ({3,7,31,127,8191,131071,524287} : Finset ℕ) := by
    by_cases hlarge : 31 ≤ k
    · have hpw : (2 : ℕ)^31 ≤ 2^k := Nat.pow_le_pow_right (by decide) hlarge
      norm_num at hpw
      omega
    · have hp' := mersenne_small ⟨k, by omega⟩
      change ((2 : ℕ)^k-1) ∈ ({3,7,31,127,8191,131071,524287} : Finset ℕ) ∨
        ¬ ((2 : ℕ)^k-1).Prime at hp'
      rw [← hk, Nat.add_sub_cancel] at hp'
      exact Or.inr (hp'.resolve_right (by simpa using hp))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hclass
  unfold tailFloor
  apply max_le hN
  split_ifs <;> omega

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 5 N &&
    Nat.blt ((2 ^ 64 + 1) * 244 * S * (N + 1) ^ (O.length + ledgerLeftA S) * (tailFloor N + 1))
      (2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ (O.length + ledgerLeftA S) * (tailFloor N - 3))

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 244 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 61 ∣ p + 1
  led : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold comp
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · exact witness_not_prime hp compositeTree272

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 61)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => c != 61 && (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && (c != 61 && X.all (fun x => (x + 1) % c != 0))) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
    cases ((y + 1) % c != 0) <;> simp
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 5 ∣ 3 ^ a * s) : 3 ^ 5 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: a simple prime of the window `[N, 2 * N - 1)` outside `X` is a candidate.

theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ} (h : St P X Y N)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) : p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 5 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 5 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hwN : 3 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * d) ≤ 2 ^ i * (3 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hzj : 0 < 3 ^ j := Nat.pos_of_ne_zero (by positivity)
  have hmem : d ∈ subProdsLe (N / 3 ^ j) (opens X) := mem_subProdsLe _ _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hzj).mpr (by rw [mul_comm]; exact hwN))
  have hled : ¬ 3 ^ 5 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ j * d)) + 1) * (3 ^ j * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
    rw [bne_iff_ne]
    exact fun h0 => hled (Nat.dvd_of_mod_eq_zero h0)
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨hpp.ne_zero, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St P X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 243 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 243 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (244 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 244 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 244 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 243 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 244 * S * (N + 1) ^ E * (tailFloor N + 1) <
      2 * 2 ^ 64 * 243 * Pi * (N - 1) ^ E * (tailFloor N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((tailFloor N : ℚ) + 1) / ((tailFloor N : ℚ) - 3)) < 2 := by
  have hM := le_tailFloor N
  have hNq : (5 : ℚ) ≤ N := by exact_mod_cast hN
  have hMq : (5 : ℚ) ≤ tailFloor N := by exact_mod_cast (hN.trans hM)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hN1 : (0 : ℚ) < (N : ℚ) - 1 := by linarith
  have hM3 : (0 : ℚ) < (tailFloor N : ℚ) - 3 := by linarith
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast [Nat.cast_sub (by omega : 1 ≤ N),
    Nat.cast_sub (show 3 ≤ tailFloor N by omega)] at hq
  have hfrac :
      (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((S : ℚ) / Pi) *
          (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
          (((tailFloor N : ℚ) + 1) / ((tailFloor N : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 244 * S * ((N : ℚ) + 1) ^ E * ((tailFloor N : ℚ) + 1)) /
      ((2 : ℚ) ^ 64 * 243 * Pi * ((N : ℚ) - 1) ^ E * ((tailFloor N : ℚ) - 3)) := by
    rw [div_pow]
    field_simp [ne_of_gt hPiq, ne_of_gt hN1, ne_of_gt hM3]
    <;> ring
  rw [hfrac, div_lt_iff₀ (by positivity)]
  nlinarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  change (2 ^ 64 + 1) * 244 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X) * (tailFloor N + 1) <
    2 * 2 ^ 64 * 243 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (tailFloor N - 3) at hnum
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 5 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega : 5 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((tailFloor N : ℚ) + 1) / ((tailFloor N : ℚ) - 3) := by
    refine tail_bound _ _ (tailFloor N) rfl (by have := le_tailFloor N; omega)
      (fun q hq => by
        have hqR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact tailFloor_le_of_mersenne (C.hP q (hRP q hqR)).1 (hQN q (hRQ q hqR)) (hpow q hq))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((tailFloor N : ℚ) + 1) / ((tailFloor N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ tailFloor N := by exact_mod_cast (hN5.trans (le_tailFloor N))
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * ((((tailFloor N : ℕ) : ℚ) + 1) / (((tailFloor N : ℕ) : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * ((((tailFloor N : ℕ) : ℚ) + 1) / (((tailFloor N : ℕ) : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          ((((tailFloor N : ℕ) : ℚ) + 1) / (((tailFloor N : ℕ) : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (244 / 243) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (244 / 243) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            ((((tailFloor N : ℕ) : ℚ) + 1) / (((tailFloor N : ℕ) : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. The search, run by the kernel.

/-- The search with fuel `f` from the state `X`, `Y`, `N`. `O`, `S`, `Pi` are the open members of `X`, the product of
the `x + 1` and the product of `X`, kept up to date; `l` holds the candidates of the window `[N, 2 * N - 1)` that
are still to be looked at. A step is a contradiction of one of the two kinds, a hole (a state proved in another
evaluation), the next window when `l` has no live member, or a split on the least live member `y` of `l`: with `y` the
closure moves to `y`, without `y` the search goes on in the same window. -/
def search (holes : List (List ℕ × List ℕ × ℕ)) :
    ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || lowOkA O S Pi N || holes.any (fun h => h.1 == X && h.2.1 == Y && h.2.2 == N) ||
      match firstLive X Y (l.length + 1) l with
      | none => search holes f X Y (2 * N - 1) O S Pi (candsA O S (2 * N - 1))
      | some (y, r) =>
        search holes f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA (opensCons y X O) ((y + 1) * S) y) &&
          search holes f X (y :: Y) N O S Pi r

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      search holes f X Y N O S Pi l = true → St P X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · rw [List.any_eq_true] at h
      obtain ⟨⟨hx, hy, hn⟩, hmem, heq⟩ := h
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at heq
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
      exact hh _ _ _ hmem hs
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine sound C holes hh f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun v hv _ => hv)
          (fun v hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsA at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold dead at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        rw [Bool.and_eq_true] at h
        have hs' : St P X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hyd'.1.1.1
        by_cases hy : y ∈ P
        · have hl : candsA (opensCons y X (opens X)) ((y + 1) * succProd X) y = cands (y :: X) y := by
            unfold cands
            rw [opens_cons]
            rfl
          exact sound C holes hh f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C holes hh f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

/-- One evaluation of the search, started at a state with the candidates of its window. -/
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (List ℕ × List ℕ × ℕ))
    (hh : ∀ X Y N, (X, Y, N) ∈ holes → St P X Y N → False) (f : ℕ) (X Y : List ℕ) (N : ℕ) (hN : 1 ≤ N)
    (h : search holes f X Y N (opens X) (succProd X) X.prod (cands X N) = true) : St P X Y N → False :=
  sound C holes hh f X Y N _ _ _ _ rfl rfl rfl hN (fun v hv _ => hv) (fun v hv => hv) h



-- Each closed subsearch is certified independently.


def x0 : List ℕ := [541, 271, 43, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y0 : List ℕ := [3847, 3181, 1663, 1117, 127, 103, 73, 67, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c0 : search [] 1501 x0 y0 2161
    (opens x0) (succProd x0) x0.prod (cands x0 2161) = true := by
  decide +kernel

theorem d0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x0 y0 2161 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c0

def x1 : List ℕ := [4194271, 1048573, 524287, 262111, 210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y1 : List ℕ := [3289087, 1737691, 524221, 149503, 69247, 18127, 16381, 13183, 9343, 4327, 823, 127, 67, 43, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c1 : search [] 1501 x1 y1 4194271
    (opens x1) (succProd x1) x1.prod (cands x1 4194271) = true := by
  decide +kernel

theorem d1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x1 y1 4194271 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c1

def x2 : List ℕ := [210943, 131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y2 : List ℕ := [149503, 69247, 18127, 16381, 13183, 9343, 4327, 823, 127, 67, 43, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c2 : search [(x1, y1, 4194271)] 1501 x2 y2 210943
    (opens x2) (succProd x2) x2.prod (cands x2 210943) = true := by
  decide +kernel

theorem d2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x2 y2 210943 → False :=
  chunk_sound C [(x1, y1, 4194271)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d1 C) _ _ _ _ (by norm_num) c2

def x3 : List ℕ := [131071, 8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y3 : List ℕ := [69247, 18127, 16381, 13183, 9343, 4327, 823, 127, 67, 43, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c3 : search [(x2, y2, 210943)] 1501 x3 y3 131071
    (opens x3) (succProd x3) x3.prod (cands x3 131071) = true := by
  decide +kernel

theorem d3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x3 y3 131071 → False :=
  chunk_sound C [(x2, y2, 210943)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d2 C) _ _ _ _ (by norm_num) c3

def x4 : List ℕ := [8191, 541, 271, 103, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y4 : List ℕ := [4327, 823, 127, 67, 43, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c4 : search [(x3, y3, 131071)] 1501 x4 y4 8191
    (opens x4) (succProd x4) x4.prod (cands x4 8191) = true := by
  decide +kernel

theorem d4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x4 y4 8191 → False :=
  chunk_sound C [(x3, y3, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d3 C) _ _ _ _ (by norm_num) c4

def x5 : List ℕ := [18541, 8191, 571, 541, 271, 127, 73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y5 : List ℕ := [16381, 9343, 4567, 4327, 103, 67, 43, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c5 : search [] 1501 x5 y5 18541
    (opens x5) (succProd x5) x5.prod (cands x5 18541) = true := by
  decide +kernel

theorem d5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x5 y5 18541 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c5

def x6 : List ℕ := [73, 37, 19, 17, 13, 11, 7, 5, 31, 61]
def y6 : List ℕ := [103, 67, 43, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c6 : search [(x5, y5, 18541)] 1501 x6 y6 73
    (opens x6) (succProd x6) x6.prod (cands x6 73) = true := by
  decide +kernel

theorem d6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x6 y6 73 → False :=
  chunk_sound C [(x5, y5, 18541)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d5 C) _ _ _ _ (by norm_num) c6

def x7 : List ℕ := [37, 19, 17, 13, 11, 7, 5, 31, 61]
def y7 : List ℕ := [43, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c7 : search [(x6, y6, 73), (x4, y4, 8191)] 1501 x7 y7 37
    (opens x7) (succProd x7) x7.prod (cands x7 37) = true := by
  decide +kernel

theorem d7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x7 y7 37 → False :=
  chunk_sound C [(x6, y6, 73), (x4, y4, 8191)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d6 C
    · exact d4 C) _ _ _ _ (by norm_num) c7

def x8 : List ℕ := [13183, 8191, 127, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61]
def y8 : List ℕ := [5503, 2143, 823, 607, 151, 37, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c8 : search [] 1501 x8 y8 13183
    (opens x8) (succProd x8) x8.prod (cands x8 13183) = true := by
  decide +kernel

theorem d8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x8 y8 13183 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c8

def x9 : List ℕ := [127, 103, 67, 43, 19, 17, 13, 11, 7, 5, 31, 61]
def y9 : List ℕ := [37, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c9 : search [(x8, y8, 13183)] 1501 x9 y9 127
    (opens x9) (succProd x9) x9.prod (cands x9 127) = true := by
  decide +kernel

theorem d9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x9 y9 127 → False :=
  chunk_sound C [(x8, y8, 13183)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d8 C) _ _ _ _ (by norm_num) c9

def x10 : List ℕ := [67, 43, 19, 17, 13, 11, 7, 5, 31, 61]
def y10 : List ℕ := [37, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c10 : search [(x9, y9, 127)] 1501 x10 y10 67
    (opens x10) (succProd x10) x10.prod (cands x10 67) = true := by
  decide +kernel

theorem d10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x10 y10 67 → False :=
  chunk_sound C [(x9, y9, 127)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d9 C) _ _ _ _ (by norm_num) c10

def x11 : List ℕ := [1117, 191, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y11 : List ℕ := [367, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c11 : search [] 1501 x11 y11 1117
    (opens x11) (succProd x11) x11.prod (cands x11 1117) = true := by
  decide +kernel

theorem d11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x11 y11 1117 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c11

def x12 : List ℕ := [367, 257, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y12 : List ℕ := [7591, 4111, 1663, 733, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c12 : search [] 1501 x12 y12 5857
    (opens x12) (succProd x12) x12.prod (cands x12 5857) = true := by
  decide +kernel

theorem d12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x12 y12 5857 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c12

def x13 : List ℕ := [1048447, 524287, 131071, 98047, 9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y13 : List ℕ := [1048573, 1008607, 851863, 819493, 803497, 262111, 252151, 76231, 71551, 16381, 7591, 6277, 5503, 1663, 1531, 1117, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c13 : search [] 1501 x13 y13 1048447
    (opens x13) (succProd x13) x13.prod (cands x13 1048447) = true := by
  decide +kernel

theorem d13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x13 y13 1048447 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c13

def x14 : List ℕ := [98047, 9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y14 : List ℕ := [76231, 71551, 16381, 7591, 6277, 5503, 1663, 1531, 1117, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c14 : search [(x13, y13, 1048447)] 1501 x14 y14 98047
    (opens x14) (succProd x14) x14.prod (cands x14 98047) = true := by
  decide +kernel

theorem d14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x14 y14 98047 → False :=
  chunk_sound C [(x13, y13, 1048447)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d13 C) _ _ _ _ (by norm_num) c14

def x15 : List ℕ := [9343, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y15 : List ℕ := [71551, 16381, 7591, 6277, 5503, 1663, 1531, 1117, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c15 : search [(x14, y14, 98047)] 1501 x15 y15 37369
    (opens x15) (succProd x15) x15.prod (cands x15 37369) = true := by
  decide +kernel

theorem d15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x15 y15 37369 → False :=
  chunk_sound C [(x14, y14, 98047)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d14 C) _ _ _ _ (by norm_num) c15

def x16 : List ℕ := [50221, 25111, 16381, 8191, 733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y16 : List ℕ := [9343, 7591, 6277, 5503, 1663, 1531, 1117, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c16 : search [] 1501 x16 y16 50221
    (opens x16) (succProd x16) x16.prod (cands x16 50221) = true := by
  decide +kernel

theorem d16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x16 y16 50221 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c16

def x17 : List ℕ := [733, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y17 : List ℕ := [6277, 5503, 1663, 1531, 1117, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c17 : search [(x16, y16, 50221), (x15, y15, 37369)] 1501 x17 y17 5857
    (opens x17) (succProd x17) x17.prod (cands x17 5857) = true := by
  decide +kernel

theorem d17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x17 y17 5857 → False :=
  chunk_sound C [(x16, y16, 50221), (x15, y15, 37369)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d16 C
    · exact d15 C) _ _ _ _ (by norm_num) c17

def x18 : List ℕ := [24481, 12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y18 : List ℕ := [16381, 11743, 9343, 7591, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c18 : search [] 1501 x18 y18 24481
    (opens x18) (succProd x18) x18.prod (cands x18 24481) = true := by
  decide +kernel

theorem d18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x18 y18 24481 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c18

def x19 : List ℕ := [16381, 12241, 8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y19 : List ℕ := [11743, 9343, 7591, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c19 : search [] 1501 x19 y19 16381
    (opens x19) (succProd x19) x19.prod (cands x19 16381) = true := by
  decide +kernel

theorem d19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x19 y19 16381 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c19

def x20 : List ℕ := [8191, 6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y20 : List ℕ := [7591, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c20 : search [(x19, y19, 16381), (x18, y18, 24481)] 1501 x20 y20 8191
    (opens x20) (succProd x20) x20.prod (cands x20 8191) = true := by
  decide +kernel

theorem d20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x20 y20 8191 → False :=
  chunk_sound C [(x19, y19, 16381), (x18, y18, 24481)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d19 C
    · exact d18 C) _ _ _ _ (by norm_num) c20

def x21 : List ℕ := [6121, 5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y21 : List ℕ := [7591, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c21 : search [(x20, y20, 8191)] 1501 x21 y21 6121
    (opens x21) (succProd x21) x21.prod (cands x21 6121) = true := by
  decide +kernel

theorem d21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x21 y21 6121 → False :=
  chunk_sound C [(x20, y20, 8191)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d20 C) _ _ _ _ (by norm_num) c21

def x22 : List ℕ := [12553, 12241, 8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y22 : List ℕ := [11743, 5503, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c22 : search [] 1501 x22 y22 12553
    (opens x22) (succProd x22) x22.prod (cands x22 12553) = true := by
  decide +kernel

theorem d22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x22 y22 12553 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c22

def x23 : List ℕ := [11743, 8191, 6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y23 : List ℕ := [5503, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c23 : search [] 1501 x23 y23 11743
    (opens x23) (succProd x23) x23.prod (cands x23 11743) = true := by
  decide +kernel

theorem d23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x23 y23 11743 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c23

def x24 : List ℕ := [4194271, 783421, 524287, 391711, 131071, 16381, 12241, 11743, 9343, 8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y24 : List ℕ := [4579327, 1048573, 803497, 97927, 71551, 24481, 7591, 6277, 5503, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c24 : search [] 1501 x24 y24 4194271
    (opens x24) (succProd x24) x24.prod (cands x24 4194271) = true := by
  decide +kernel

theorem d24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x24 y24 4194271 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c24

def x25 : List ℕ := [9343, 8191, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y25 : List ℕ := [7591, 6277, 5503, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c25 : search [(x24, y24, 4194271)] 1501 x25 y25 9343
    (opens x25) (succProd x25) x25.prod (cands x25 9343) = true := by
  decide +kernel

theorem d25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x25 y25 9343 → False :=
  chunk_sound C [(x24, y24, 4194271)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d24 C) _ _ _ _ (by norm_num) c25

def x26 : List ℕ := [7591, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y26 : List ℕ := [6277, 5503, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c26 : search [] 1501 x26 y26 7591
    (opens x26) (succProd x26) x26.prod (cands x26 7591) = true := by
  decide +kernel

theorem d26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x26 y26 7591 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c26

def x27 : List ℕ := [6277, 6121, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y27 : List ℕ := [5503, 1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c27 : search [(x23, y23, 11743), (x22, y22, 12553)] 1501 x27 y27 6277
    (opens x27) (succProd x27) x27.prod (cands x27 6277) = true := by
  decide +kernel

theorem d27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x27 y27 6277 → False :=
  chunk_sound C [(x23, y23, 11743), (x22, y22, 12553)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d23 C
    · exact d22 C) _ _ _ _ (by norm_num) c27

def x28 : List ℕ := [5503, 3061, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y28 : List ℕ := [1663, 1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c28 : search [(x21, y21, 6121)] 1501 x28 y28 5503
    (opens x28) (succProd x28) x28.prod (cands x28 5503) = true := by
  decide +kernel

theorem d28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x28 y28 5503 → False :=
  chunk_sound C [(x21, y21, 6121)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d21 C) _ _ _ _ (by norm_num) c28

def x29 : List ℕ := [1663, 1531, 383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y29 : List ℕ := [1117, 733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c29 : search [] 1501 x29 y29 1663
    (opens x29) (succProd x29) x29.prod (cands x29 1663) = true := by
  decide +kernel

theorem d29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x29 y29 1663 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c29

def x30 : List ℕ := [383, 367, 73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y30 : List ℕ := [733, 311, 257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c30 : search [(x29, y29, 1663), (x28, y28, 5503), (x27, y27, 6277), (x26, y26, 7591), (x25, y25, 9343)] 1501 x30 y30 383
    (opens x30) (succProd x30) x30.prod (cands x30 383) = true := by
  decide +kernel

theorem d30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x30 y30 383 → False :=
  chunk_sound C [(x29, y29, 1663), (x28, y28, 5503), (x27, y27, 6277), (x26, y26, 7591), (x25, y25, 9343)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d29 C
    · exact d28 C
    · exact d27 C
    · exact d26 C
    · exact d25 C) _ _ _ _ (by norm_num) c30

def x31 : List ℕ := [73, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y31 : List ℕ := [257, 191, 137, 127, 103, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c31 : search [(x30, y30, 383), (x17, y17, 5857)] 1501 x31 y31 145
    (opens x31) (succProd x31) x31.prod (cands x31 145) = true := by
  decide +kernel

theorem d31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x31 y31 145 → False :=
  chunk_sound C [(x30, y30, 383), (x17, y17, 5857)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d30 C
    · exact d17 C) _ _ _ _ (by norm_num) c31

def x32 : List ℕ := [108631, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y32 : List ℕ := [210943, 196583, 195071, 156971, 132071, 131071, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c32 : search [] 1501 x32 y32 108631
    (opens x32) (succProd x32) x32.prod (cands x32 108631) = true := by
  decide +kernel

theorem d32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x32 y32 108631 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c32

def x33 : List ℕ := [108631, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y33 : List ℕ := [131071, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c33 : search [(x32, y32, 108631)] 1501 x33 y33 108631
    (opens x33) (succProd x33) x33.prod (cands x33 108631) = true := by
  decide +kernel

theorem d33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x33 y33 108631 → False :=
  chunk_sound C [(x32, y32, 108631)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d32 C) _ _ _ _ (by norm_num) c33

def x34 : List ℕ := [131071, 121951, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y34 : List ℕ := [524287, 372871, 262111, 196583, 195071, 132071, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c34 : search [] 1501 x34 y34 524281
    (opens x34) (succProd x34) x34.prod (cands x34 524281) = true := by
  decide +kernel

theorem d34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x34 y34 524281 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c34

def x35 : List ℕ := [121951, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y35 : List ℕ := [131071, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c35 : search [] 1501 x35 y35 121951
    (opens x35) (succProd x35) x35.prod (cands x35 121951) = true := by
  decide +kernel

theorem d35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x35 y35 121951 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c35

def x36 : List ℕ := [195071, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y36 : List ℕ := [262111, 210943, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c36 : search [] 1501 x36 y36 195071
    (opens x36) (succProd x36) x36.prod (cands x36 195071) = true := by
  decide +kernel

theorem d36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x36 y36 195071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c36

def x37 : List ℕ := [196583, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y37 : List ℕ := [407221, 372871, 210943, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c37 : search [] 1501 x37 y37 393165
    (opens x37) (succProd x37) x37.prod (cands x37 393165) = true := by
  decide +kernel

theorem d37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x37 y37 393165 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c37

def x38 : List ℕ := [524287, 262111, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y38 : List ℕ := [8386571, 4886663, 4194271, 3145721, 2607167, 1397761, 1265657, 1048573, 786431, 780287, 524221, 451103, 407221, 372871, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c38 : search [] 1501 x38 y38 4194289
    (opens x38) (succProd x38) x38.prod (cands x38 4194289) = true := by
  decide +kernel

theorem d38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x38 y38 4194289 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c38

def x39 : List ℕ := [1048447, 524287, 372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y39 : List ℕ := [786431, 745741, 407221, 262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c39 : search [] 1501 x39 y39 1048447
    (opens x39) (succProd x39) x39.prod (cands x39 1048447) = true := by
  decide +kernel

theorem d39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x39 y39 1048447 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c39

def x40 : List ℕ := [524287, 407221, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y40 : List ℕ := [780287, 372871, 262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c40 : search [] 1501 x40 y40 524287
    (opens x40) (succProd x40) x40.prod (cands x40 524287) = true := by
  decide +kernel

theorem d40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x40 y40 524287 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c40

def x41 : List ℕ := [1048573, 1048447, 524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y41 : List ℕ := [786431, 780287, 451103, 407221, 372871, 262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c41 : search [] 1501 x41 y41 1048573
    (opens x41) (succProd x41) x41.prod (cands x41 1048573) = true := by
  decide +kernel

theorem d41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x41 y41 1048573 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c41

def x42 : List ℕ := [524287, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y42 : List ℕ := [780287, 451103, 407221, 372871, 262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c42 : search [(x41, y41, 1048573)] 1501 x42 y42 524287
    (opens x42) (succProd x42) x42.prod (cands x42 524287) = true := by
  decide +kernel

theorem d42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x42 y42 524287 → False :=
  chunk_sound C [(x41, y41, 1048573)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d41 C) _ _ _ _ (by norm_num) c42

def x43 : List ℕ := [372871, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y43 : List ℕ := [262111, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c43 : search [(x39, y39, 1048447)] 1501 x43 y43 372871
    (opens x43) (succProd x43) x43.prod (cands x43 372871) = true := by
  decide +kernel

theorem d43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x43 y43 372871 → False :=
  chunk_sound C [(x39, y39, 1048447)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d39 C) _ _ _ _ (by norm_num) c43

def x44 : List ℕ := [262111, 210943, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y44 : List ℕ := [196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c44 : search [(x38, y38, 4194289)] 1501 x44 y44 262111
    (opens x44) (succProd x44) x44.prod (cands x44 262111) = true := by
  decide +kernel

theorem d44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x44 y44 262111 → False :=
  chunk_sound C [(x38, y38, 4194289)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d38 C) _ _ _ _ (by norm_num) c44

def x45 : List ℕ := [524287, 524221, 372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y45 : List ℕ := [4194271, 3145721, 1048573, 786431, 745741, 731711, 407221, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c45 : search [] 1501 x45 y45 2097145
    (opens x45) (succProd x45) x45.prod (cands x45 2097145) = true := by
  decide +kernel

theorem d45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x45 y45 2097145 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c45

def x46 : List ℕ := [372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y46 : List ℕ := [524221, 407221, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c46 : search [] 1501 x46 y46 372871
    (opens x46) (succProd x46) x46.prod (cands x46 372871) = true := by
  decide +kernel

theorem d46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x46 y46 372871 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c46

def x47 : List ℕ := [407221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y47 : List ℕ := [524221, 372871, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c47 : search [] 1501 x47 y47 407221
    (opens x47) (succProd x47) x47.prod (cands x47 407221) = true := by
  decide +kernel

theorem d47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x47 y47 407221 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c47

def x48 : List ℕ := [1048573, 524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y48 : List ℕ := [907223, 786431, 780287, 731711, 451103, 407221, 372871, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c48 : search [] 1501 x48 y48 1048573
    (opens x48) (succProd x48) x48.prod (cands x48 1048573) = true := by
  decide +kernel

theorem d48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x48 y48 1048573 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c48

def x49 : List ℕ := [524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y49 : List ℕ := [780287, 731711, 451103, 407221, 372871, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c49 : search [(x48, y48, 1048573)] 1501 x49 y49 524287
    (opens x49) (succProd x49) x49.prod (cands x49 524287) = true := by
  decide +kernel

theorem d49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x49 y49 524287 → False :=
  chunk_sound C [(x48, y48, 1048573)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d48 C) _ _ _ _ (by norm_num) c49

def x50 : List ℕ := [262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y50 : List ℕ := [524221, 451103, 407221, 372871, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c50 : search [] 1501 x50 y50 524221
    (opens x50) (succProd x50) x50.prod (cands x50 524221) = true := by
  decide +kernel

theorem d50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x50 y50 524221 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c50

def x51 : List ℕ := [262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y51 : List ℕ := [372871, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c51 : search [(x50, y50, 524221), (x49, y49, 524287), (x47, y47, 407221)] 1501 x51 y51 262111
    (opens x51) (succProd x51) x51.prod (cands x51 262111) = true := by
  decide +kernel

theorem d51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x51 y51 262111 → False :=
  chunk_sound C [(x50, y50, 524221), (x49, y49, 524287), (x47, y47, 407221)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d50 C
    · exact d49 C
    · exact d47 C) _ _ _ _ (by norm_num) c51

def x52 : List ℕ := [407221, 372871, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y52 : List ℕ := [262111, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c52 : search [] 1501 x52 y52 407221
    (opens x52) (succProd x52) x52.prod (cands x52 407221) = true := by
  decide +kernel

theorem d52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x52 y52 407221 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c52

def x53 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y53 : List ℕ := [372871, 262111, 210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c53 : search [] 1501 x53 y53 262141
    (opens x53) (succProd x53) x53.prod (cands x53 262141) = true := by
  decide +kernel

theorem d53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x53 y53 262141 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c53

def x54 : List ℕ := [262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y54 : List ℕ := [210943, 196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c54 : search [(x51, y51, 262111), (x46, y46, 372871), (x45, y45, 2097145)] 1501 x54 y54 262111
    (opens x54) (succProd x54) x54.prod (cands x54 262111) = true := by
  decide +kernel

theorem d54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x54 y54 262111 → False :=
  chunk_sound C [(x51, y51, 262111), (x46, y46, 372871), (x45, y45, 2097145)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d51 C
    · exact d46 C
    · exact d45 C) _ _ _ _ (by norm_num) c54

def x55 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y55 : List ℕ := [196583, 195071, 182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c55 : search [(x44, y44, 262111), (x43, y43, 372871), (x42, y42, 524287), (x40, y40, 524287), (x54, y54, 262111), (x53, y53, 262141), (x52, y52, 407221)] 1501 x55 y55 131071
    (opens x55) (succProd x55) x55.prod (cands x55 131071) = true := by
  decide +kernel

theorem d55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x55 y55 131071 → False :=
  chunk_sound C [(x44, y44, 262111), (x43, y43, 372871), (x42, y42, 524287), (x40, y40, 524287), (x54, y54, 262111), (x53, y53, 262141), (x52, y52, 407221)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d44 C
    · exact d43 C
    · exact d42 C
    · exact d40 C
    · exact d54 C
    · exact d53 C
    · exact d52 C) _ _ _ _ (by norm_num) c55

def x56 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y56 : List ℕ := [182927, 162947, 156971, 132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c56 : search [(x55, y55, 131071), (x37, y37, 393165), (x36, y36, 195071)] 1501 x56 y56 131071
    (opens x56) (succProd x56) x56.prod (cands x56 131071) = true := by
  decide +kernel

theorem d56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x56 y56 131071 → False :=
  chunk_sound C [(x55, y55, 131071), (x37, y37, 393165), (x36, y36, 195071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d55 C
    · exact d37 C
    · exact d36 C) _ _ _ _ (by norm_num) c56

def x57 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y57 : List ℕ := [132071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c57 : search [(x56, y56, 131071)] 1501 x57 y57 131071
    (opens x57) (succProd x57) x57.prod (cands x57 131071) = true := by
  decide +kernel

theorem d57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x57 y57 131071 → False :=
  chunk_sound C [(x56, y56, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d56 C) _ _ _ _ (by norm_num) c57

def x58 : List ℕ := [210943, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y58 : List ℕ := [196583, 195071, 182927, 162947, 156971, 132071, 131071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c58 : search [] 1501 x58 y58 210943
    (opens x58) (succProd x58) x58.prod (cands x58 210943) = true := by
  decide +kernel

theorem d58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x58 y58 210943 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c58

def x59 : List ℕ := [8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y59 : List ℕ := [182927, 162947, 156971, 132071, 131071, 121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c59 : search [(x58, y58, 210943)] 1501 x59 y59 131041
    (opens x59) (succProd x59) x59.prod (cands x59 131041) = true := by
  decide +kernel

theorem d59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x59 y59 131041 → False :=
  chunk_sound C [(x58, y58, 210943)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d58 C) _ _ _ _ (by norm_num) c59

def x60 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y60 : List ℕ := [121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c60 : search [(x57, y57, 131071)] 1501 x60 y60 131071
    (opens x60) (succProd x60) x60.prod (cands x60 131071) = true := by
  decide +kernel

theorem d60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x60 y60 131071 → False :=
  chunk_sound C [(x57, y57, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d57 C) _ _ _ _ (by norm_num) c60

def x61 : List ℕ := [8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y61 : List ℕ := [121951, 108631, 91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c61 : search [(x60, y60, 131071), (x59, y59, 131041)] 1501 x61 y61 65521
    (opens x61) (succProd x61) x61.prod (cands x61 65521) = true := by
  decide +kernel

theorem d61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x61 y61 65521 → False :=
  chunk_sound C [(x60, y60, 131071), (x59, y59, 131041)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d60 C
    · exact d59 C) _ _ _ _ (by norm_num) c61

def x62 : List ℕ := [108631, 8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y62 : List ℕ := [91463, 79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c62 : search [(x33, y33, 108631)] 1501 x62 y62 108631
    (opens x62) (succProd x62) x62.prod (cands x62 108631) = true := by
  decide +kernel

theorem d62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x62 y62 108631 → False :=
  chunk_sound C [(x33, y33, 108631)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d33 C) _ _ _ _ (by norm_num) c62

def x63 : List ℕ := [8191, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y63 : List ℕ := [79103, 48767, 39551, 37591, 26161, 16381, 14207, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c63 : search [(x62, y62, 108631), (x61, y61, 65521), (x35, y35, 121951), (x34, y34, 524281)] 1501 x63 y63 65521
    (opens x63) (succProd x63) x63.prod (cands x63 65521) = true := by
  decide +kernel

theorem d63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x63 y63 65521 → False :=
  chunk_sound C [(x62, y62, 108631), (x61, y61, 65521), (x35, y35, 121951), (x34, y34, 524281)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d62 C
    · exact d61 C
    · exact d35 C
    · exact d34 C) _ _ _ _ (by norm_num) c63

def x64 : List ℕ := [37591, 11743, 5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y64 : List ℕ := [70457, 39551, 26161, 14207, 13183, 9887, 9397, 8807, 8191, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c64 : search [] 1501 x64 y64 37591
    (opens x64) (succProd x64) x64.prod (cands x64 37591) = true := by
  decide +kernel

theorem d64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x64 y64 37591 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c64

def x65 : List ℕ := [5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y65 : List ℕ := [9887, 9397, 8807, 8191, 7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c65 : search [(x64, y64, 37591)] 1501 x65 y65 5503
    (opens x65) (succProd x65) x65.prod (cands x65 5503) = true := by
  decide +kernel

theorem d65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x65 y65 5503 → False :=
  chunk_sound C [(x64, y64, 37591)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d64 C) _ _ _ _ (by norm_num) c65

def x66 : List ℕ := [5503, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y66 : List ℕ := [7621, 7103, 6143, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c66 : search [(x63, y63, 65521), (x65, y65, 5503)] 1501 x66 y66 5503
    (opens x66) (succProd x66) x66.prod (cands x66 5503) = true := by
  decide +kernel

theorem d66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x66 y66 5503 → False :=
  chunk_sound C [(x63, y63, 65521), (x65, y65, 5503)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d63 C
    · exact d65 C) _ _ _ _ (by norm_num) c66

def x67 : List ℕ := [1572607, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y67 : List ℕ := [1209631, 1048573, 1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c67 : search [] 1501 x67 y67 1572607
    (opens x67) (succProd x67) x67.prod (cands x67 1572607) = true := by
  decide +kernel

theorem d67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x67 y67 1572607 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c67

def x68 : List ℕ := [1048573, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y68 : List ℕ := [1048447, 566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c68 : search [] 1501 x68 y68 1048573
    (opens x68) (succProd x68) x68.prod (cands x68 1048573) = true := by
  decide +kernel

theorem d68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x68 y68 1048573 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c68

def x69 : List ℕ := [1048447, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y69 : List ℕ := [566911, 504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c69 : search [] 1501 x69 y69 1048447
    (opens x69) (succProd x69) x69.prod (cands x69 1048447) = true := by
  decide +kernel

theorem d69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x69 y69 1048447 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c69

def x70 : List ℕ := [524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y70 : List ℕ := [504991, 262111, 210943, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c70 : search [(x69, y69, 1048447), (x68, y68, 1048573), (x67, y67, 1572607)] 1501 x70 y70 524287
    (opens x70) (succProd x70) x70.prod (cands x70 524287) = true := by
  decide +kernel

theorem d70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x70 y70 524287 → False :=
  chunk_sound C [(x69, y69, 1048447), (x68, y68, 1048573), (x67, y67, 1572607)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d69 C
    · exact d68 C
    · exact d67 C) _ _ _ _ (by norm_num) c70

def x71 : List ℕ := [210943, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y71 : List ℕ := [131071, 75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c71 : search [] 1501 x71 y71 210943
    (opens x71) (succProd x71) x71.prod (cands x71 210943) = true := by
  decide +kernel

theorem d71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x71 y71 210943 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c71

def x72 : List ℕ := [131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y72 : List ℕ := [75181, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c72 : search [(x70, y70, 524287)] 1501 x72 y72 131071
    (opens x72) (succProd x72) x72.prod (cands x72 131071) = true := by
  decide +kernel

theorem d72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x72 y72 131071 → False :=
  chunk_sound C [(x70, y70, 524287)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d70 C) _ _ _ _ (by norm_num) c72

def x73 : List ℕ := [8191, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y73 : List ℕ := [37591, 26161, 24571, 16381, 13183, 11743, 9397, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c73 : search [] 1501 x73 y73 32761
    (opens x73) (succProd x73) x73.prod (cands x73 32761) = true := by
  decide +kernel

theorem d73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x73 y73 32761 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c73

def x74 : List ℕ := [131071, 49141, 24571, 11743, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y74 : List ℕ := [210943, 121951, 37591, 26161, 13183, 9397, 8191, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c74 : search [] 1501 x74 y74 131071
    (opens x74) (succProd x74) x74.prod (cands x74 131071) = true := by
  decide +kernel

theorem d74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x74 y74 131071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c74

def x75 : List ℕ := [24571, 11743, 6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y75 : List ℕ := [13183, 9397, 8191, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c75 : search [(x74, y74, 131071)] 1501 x75 y75 24571
    (opens x75) (succProd x75) x75.prod (cands x75 24571) = true := by
  decide +kernel

theorem d75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x75 y75 24571 → False :=
  chunk_sound C [(x74, y74, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d74 C) _ _ _ _ (by norm_num) c75

def x76 : List ℕ := [6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y76 : List ℕ := [9397, 8191, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c76 : search [(x75, y75, 24571)] 1501 x76 y76 6143
    (opens x76) (succProd x76) x76.prod (cands x76 6143) = true := by
  decide +kernel

theorem d76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x76 y76 6143 → False :=
  chunk_sound C [(x75, y75, 24571)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d75 C) _ _ _ _ (by norm_num) c76

def x77 : List ℕ := [6143, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y77 : List ℕ := [8191, 7621, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c77 : search [(x76, y76, 6143)] 1501 x77 y77 6143
    (opens x77) (succProd x77) x77.prod (cands x77 6143) = true := by
  decide +kernel

theorem d77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x77 y77 6143 → False :=
  chunk_sound C [(x76, y76, 6143)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d76 C) _ _ _ _ (by norm_num) c77

def x78 : List ℕ := [210943, 131071, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y78 : List ℕ := [56821, 26161, 16381, 13183, 11743, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c78 : search [] 1501 x78 y78 210943
    (opens x78) (succProd x78) x78.prod (cands x78 210943) = true := by
  decide +kernel

theorem d78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x78 y78 210943 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c78

def x79 : List ℕ := [56821, 28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y79 : List ℕ := [26161, 16381, 13183, 11743, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c79 : search [] 1501 x79 y79 56821
    (opens x79) (succProd x79) x79.prod (cands x79 56821) = true := by
  decide +kernel

theorem d79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x79 y79 56821 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c79

def x80 : List ℕ := [28411, 8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y80 : List ℕ := [26161, 16381, 13183, 11743, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c80 : search [(x79, y79, 56821), (x78, y78, 210943)] 1501 x80 y80 28411
    (opens x80) (succProd x80) x80.prod (cands x80 28411) = true := by
  decide +kernel

theorem d80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x80 y80 28411 → False :=
  chunk_sound C [(x79, y79, 56821), (x78, y78, 210943)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d79 C
    · exact d78 C) _ _ _ _ (by norm_num) c80

def x81 : List ℕ := [8191, 7103, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y81 : List ℕ := [6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c81 : search [(x80, y80, 28411)] 1501 x81 y81 8191
    (opens x81) (succProd x81) x81.prod (cands x81 8191) = true := by
  decide +kernel

theorem d81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x81 y81 8191 → False :=
  chunk_sound C [(x80, y80, 28411)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d80 C) _ _ _ _ (by norm_num) c81

def x82 : List ℕ := [131071, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y82 : List ℕ := [31459487, 23411711, 16781441, 16776191, 12482321, 11184127, 8454143, 6059903, 5852927, 4226297, 4194271, 3901951, 2097023, 2019967, 786431, 780287, 757487, 699007, 528383, 524287, 504991, 393143, 372871, 262127, 243871, 195071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c82 : search [] 1501 x82 y82 16776961
    (opens x82) (succProd x82) x82.prod (cands x82 16776961) = true := by
  decide +kernel

theorem d82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x82 y82 16776961 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c82

def x83 : List ℕ := [243871, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y83 : List ℕ := [195071, 131071, 131063, 66047, 48767, 33023, 15241, 11743, 8807, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c83 : search [] 1501 x83 y83 243871
    (opens x83) (succProd x83) x83.prod (cands x83 243871) = true := by
  decide +kernel

theorem d83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x83 y83 243871 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c83

def x84 : List ℕ := [16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y84 : List ℕ := [15241, 11743, 8807, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c84 : search [(x83, y83, 243871), (x82, y82, 16776961)] 1501 x84 y84 16381
    (opens x84) (succProd x84) x84.prod (cands x84 16381) = true := by
  decide +kernel

theorem d84 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x84 y84 16381 → False :=
  chunk_sound C [(x83, y83, 243871), (x82, y82, 16776961)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d83 C
    · exact d82 C) _ _ _ _ (by norm_num) c84

def x85 : List ℕ := [15241, 8191, 7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y85 : List ℕ := [11743, 8807, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c85 : search [] 1501 x85 y85 15241
    (opens x85) (succProd x85) x85.prod (cands x85 15241) = true := by
  decide +kernel

theorem d85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x85 y85 15241 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c85

def x86 : List ℕ := [131071, 13183, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y86 : List ℕ := [404113, 262111, 37591, 35227, 16381, 9397, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c86 : search [] 1501 x86 y86 262141
    (opens x86) (succProd x86) x86.prod (cands x86 262141) = true := by
  decide +kernel

theorem d86 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x86 y86 262141 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c86

def x87 : List ℕ := [131071, 75181, 37591, 35227, 8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y87 : List ℕ := [210943, 26161, 16381, 13183, 9397, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c87 : search [] 1501 x87 y87 131071
    (opens x87) (succProd x87) x87.prod (cands x87 131071) = true := by
  decide +kernel

theorem d87 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x87 y87 131071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c87

def x88 : List ℕ := [8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y88 : List ℕ := [26161, 16381, 13183, 9397, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c88 : search [(x87, y87, 131071)] 1501 x88 y88 17613
    (opens x88) (succProd x88) x88.prod (cands x88 17613) = true := by
  decide +kernel

theorem d88 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x88 y88 17613 → False :=
  chunk_sound C [(x87, y87, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d87 C) _ _ _ _ (by norm_num) c88

def x89 : List ℕ := [11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y89 : List ℕ := [225527, 210943, 196583, 131071, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c89 : search [] 1501 x89 y89 187873
    (opens x89) (succProd x89) x89.prod (cands x89 187873) = true := by
  decide +kernel

theorem d89 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x89 y89 187873 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c89

def x90 : List ℕ := [131071, 11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y90 : List ℕ := [79103, 70457, 66047, 53147, 39551, 33023, 26573, 18793, 16381, 13183, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c90 : search [] 1501 x90 y90 131071
    (opens x90) (succProd x90) x90.prod (cands x90 131071) = true := by
  decide +kernel

theorem d90 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x90 y90 131071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c90

def x91 : List ℕ := [262111, 131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y91 : List ℕ := [504991, 316391, 225527, 196583, 66047, 33023, 18793, 16381, 11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c91 : search [] 1501 x91 y91 262111
    (opens x91) (succProd x91) x91.prod (cands x91 262111) = true := by
  decide +kernel

theorem d91 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x91 y91 262111 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c91

def x92 : List ℕ := [131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y92 : List ℕ := [225527, 196583, 66047, 33023, 18793, 16381, 11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c92 : search [(x91, y91, 262111)] 1501 x92 y92 131071
    (opens x92) (succProd x92) x92.prod (cands x92 131071) = true := by
  decide +kernel

theorem d92 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x92 y92 131071 → False :=
  chunk_sound C [(x91, y91, 262111)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d91 C) _ _ _ _ (by norm_num) c92

def x93 : List ℕ := [33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y93 : List ℕ := [131071, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c93 : search [] 1501 x93 y93 66045
    (opens x93) (succProd x93) x93.prod (cands x93 66045) = true := by
  decide +kernel

theorem d93 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x93 y93 66045 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c93

def x94 : List ℕ := [18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y94 : List ℕ := [79103, 66047, 53147, 39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c94 : search [] 1501 x94 y94 75169
    (opens x94) (succProd x94) x94.prod (cands x94 75169) = true := by
  decide +kernel

theorem d94 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x94 y94 75169 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c94

def x95 : List ℕ := [18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y95 : List ℕ := [53147, 39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c95 : search [(x94, y94, 75169)] 1501 x95 y95 37585
    (opens x95) (succProd x95) x95.prod (cands x95 37585) = true := by
  decide +kernel

theorem d95 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x95 y95 37585 → False :=
  chunk_sound C [(x94, y94, 75169)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d94 C) _ _ _ _ (by norm_num) c95

def x96 : List ℕ := [18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y96 : List ℕ := [39551, 33023, 26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c96 : search [(x95, y95, 37585)] 1501 x96 y96 37585
    (opens x96) (succProd x96) x96.prod (cands x96 37585) = true := by
  decide +kernel

theorem d96 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x96 y96 37585 → False :=
  chunk_sound C [(x95, y95, 37585)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d95 C) _ _ _ _ (by norm_num) c96

def x97 : List ℕ := [33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y97 : List ℕ := [26573, 16381, 13183, 11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c97 : search [(x93, y93, 66045)] 1501 x97 y97 33023
    (opens x97) (succProd x97) x97.prod (cands x97 33023) = true := by
  decide +kernel

theorem d97 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x97 y97 33023 → False :=
  chunk_sound C [(x93, y93, 66045)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d93 C) _ _ _ _ (by norm_num) c97

def x98 : List ℕ := [9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y98 : List ℕ := [13183, 11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c98 : search [(x97, y97, 33023), (x96, y96, 37585)] 1501 x98 y98 9397
    (opens x98) (succProd x98) x98.prod (cands x98 9397) = true := by
  decide +kernel

theorem d98 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x98 y98 9397 → False :=
  chunk_sound C [(x97, y97, 33023), (x96, y96, 37585)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d97 C
    · exact d96 C) _ _ _ _ (by norm_num) c98

def x99 : List ℕ := [9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y99 : List ℕ := [11743, 9887, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c99 : search [(x98, y98, 9397), (x92, y92, 131071)] 1501 x99 y99 9397
    (opens x99) (succProd x99) x99.prod (cands x99 9397) = true := by
  decide +kernel

theorem d99 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x99 y99 9397 → False :=
  chunk_sound C [(x98, y98, 9397), (x92, y92, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d98 C
    · exact d92 C) _ _ _ _ (by norm_num) c99

def x100 : List ℕ := [262111, 131071, 11743, 9887, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y100 : List ℕ := [37591, 16381, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c100 : search [] 1501 x100 y100 262111
    (opens x100) (succProd x100) x100.prod (cands x100 262111) = true := by
  decide +kernel

theorem d100 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x100 y100 262111 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c100

def x101 : List ℕ := [1048573, 1048447, 524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y101 : List ℕ := [786431, 563663, 528383, 316391, 262111, 196583, 75181, 70457, 66047, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c101 : search [] 1501 x101 y101 1048573
    (opens x101) (succProd x101) x101.prod (cands x101 1048573) = true := by
  decide +kernel

theorem d101 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x101 y101 1048573 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c101

def x102 : List ℕ := [524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y102 : List ℕ := [316391, 262111, 196583, 75181, 70457, 66047, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c102 : search [(x101, y101, 1048573)] 1501 x102 y102 524287
    (opens x102) (succProd x102) x102.prod (cands x102 524287) = true := by
  decide +kernel

theorem d102 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x102 y102 524287 → False :=
  chunk_sound C [(x101, y101, 1048573)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d101 C) _ _ _ _ (by norm_num) c102

def x103 : List ℕ := [13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y103 : List ℕ := [37591, 33023, 16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c103 : search [] 1501 x103 y103 26365
    (opens x103) (succProd x103) x103.prod (cands x103 26365) = true := by
  decide +kernel

theorem d103 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x103 y103 26365 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c103

def x104 : List ℕ := [33023, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y104 : List ℕ := [16381, 14207, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c104 : search [] 1501 x104 y104 33023
    (opens x104) (succProd x104) x104.prod (cands x104 33023) = true := by
  decide +kernel

theorem d104 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x104 y104 33023 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c104

def x105 : List ℕ := [563663, 524287, 131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y105 : List ℕ := [528383, 393143, 210943, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c105 : search [] 1501 x105 y105 563663
    (opens x105) (succProd x105) x105.prod (cands x105 563663) = true := by
  decide +kernel

theorem d105 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x105 y105 563663 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c105

def x106 : List ℕ := [131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y106 : List ℕ := [393143, 210943, 79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c106 : search [(x105, y105, 563663)] 1501 x106 y106 262141
    (opens x106) (succProd x106) x106.prod (cands x106 262141) = true := by
  decide +kernel

theorem d106 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x106 y106 262141 → False :=
  chunk_sound C [(x105, y105, 563663)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d105 C) _ _ _ _ (by norm_num) c106

def x107 : List ℕ := [75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y107 : List ℕ := [79103, 70457, 66047, 53147, 39551, 33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c107 : search [(x106, y106, 262141)] 1501 x107 y107 75181
    (opens x107) (succProd x107) x107.prod (cands x107 75181) = true := by
  decide +kernel

theorem d107 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x107 y107 75181 → False :=
  chunk_sound C [(x106, y106, 262141)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d106 C) _ _ _ _ (by norm_num) c107

def x108 : List ℕ := [37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y108 : List ℕ := [33023, 26573, 26161, 14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c108 : search [(x107, y107, 75181)] 1501 x108 y108 37591
    (opens x108) (succProd x108) x108.prod (cands x108 37591) = true := by
  decide +kernel

theorem d108 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x108 y108 37591 → False :=
  chunk_sound C [(x107, y107, 75181)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d107 C) _ _ _ _ (by norm_num) c108

def x109 : List ℕ := [16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y109 : List ℕ := [14207, 13183, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c109 : search [(x108, y108, 37591)] 1501 x109 y109 16381
    (opens x109) (succProd x109) x109.prod (cands x109 16381) = true := by
  decide +kernel

theorem d109 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x109 y109 16381 → False :=
  chunk_sound C [(x108, y108, 37591)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d108 C) _ _ _ _ (by norm_num) c109

def x110 : List ℕ := [11743, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y110 : List ℕ := [13183, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c110 : search [(x109, y109, 16381)] 1501 x110 y110 11743
    (opens x110) (succProd x110) x110.prod (cands x110 11743) = true := by
  decide +kernel

theorem d110 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x110 y110 11743 → False :=
  chunk_sound C [(x109, y109, 16381)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d109 C) _ _ _ _ (by norm_num) c110

def x111 : List ℕ := [524287, 131071, 52321, 26161, 16381, 14207, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y111 : List ℕ := [504991, 56827, 13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c111 : search [] 1501 x111 y111 524287
    (opens x111) (succProd x111) x111.prod (cands x111 524287) = true := by
  decide +kernel

theorem d111 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x111 y111 524287 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c111

def x112 : List ℕ := [8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y112 : List ℕ := [13183, 11743, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c112 : search [(x111, y111, 524287)] 1501 x112 y112 8191
    (opens x112) (succProd x112) x112.prod (cands x112 8191) = true := by
  decide +kernel

theorem d112 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x112 y112 8191 → False :=
  chunk_sound C [(x111, y111, 524287)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d111 C) _ _ _ _ (by norm_num) c112

def x113 : List ℕ := [8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y113 : List ℕ := [11743, 9887, 9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c113 : search [(x112, y112, 8191)] 1501 x113 y113 8191
    (opens x113) (succProd x113) x113.prod (cands x113 8191) = true := by
  decide +kernel

theorem d113 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x113 y113 8191 → False :=
  chunk_sound C [(x112, y112, 8191)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d112 C) _ _ _ _ (by norm_num) c113

def x114 : List ℕ := [9887, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y114 : List ℕ := [9397, 8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c114 : search [(x100, y100, 262111)] 1501 x114 y114 9887
    (opens x114) (succProd x114) x114.prod (cands x114 9887) = true := by
  decide +kernel

theorem d114 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x114 y114 9887 → False :=
  chunk_sound C [(x100, y100, 262111)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d100 C) _ _ _ _ (by norm_num) c114

def x115 : List ℕ := [9397, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y115 : List ℕ := [8807, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c115 : search [(x99, y99, 9397), (x90, y90, 131071), (x89, y89, 187873)] 1501 x115 y115 9397
    (opens x115) (succProd x115) x115.prod (cands x115 9397) = true := by
  decide +kernel

theorem d115 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x115 y115 9397 → False :=
  chunk_sound C [(x99, y99, 9397), (x90, y90, 131071), (x89, y89, 187873)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d99 C
    · exact d90 C
    · exact d89 C) _ _ _ _ (by norm_num) c115

def x116 : List ℕ := [8807, 8191, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y116 : List ℕ := [7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c116 : search [(x86, y86, 262141), (x88, y88, 17613)] 1501 x116 y116 8807
    (opens x116) (succProd x116) x116.prod (cands x116 8807) = true := by
  decide +kernel

theorem d116 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x116 y116 8807 → False :=
  chunk_sound C [(x86, y86, 262141), (x88, y88, 17613)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d86 C
    · exact d88 C) _ _ _ _ (by norm_num) c116

def x117 : List ℕ := [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y117 : List ℕ := [8191, 7621, 7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c117 : search [] 1501 x117 y117 5857
    (opens x117) (succProd x117) x117.prod (cands x117 5857) = true := by
  decide +kernel

theorem d117 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x117 y117 5857 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c117

def x118 : List ℕ := [7621, 367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y118 : List ℕ := [7103, 6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c118 : search [(x85, y85, 15241), (x84, y84, 16381)] 1501 x118 y118 7621
    (opens x118) (succProd x118) x118.prod (cands x118 7621) = true := by
  decide +kernel

theorem d118 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x118 y118 7621 → False :=
  chunk_sound C [(x85, y85, 15241), (x84, y84, 16381)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d85 C
    · exact d84 C) _ _ _ _ (by norm_num) c118

def x119 : List ℕ := [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y119 : List ℕ := [6143, 5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c119 : search [(x118, y118, 7621), (x117, y117, 5857), (x116, y116, 8807), (x115, y115, 9397), (x114, y114, 9887), (x113, y113, 8191), (x110, y110, 11743), (x104, y104, 33023), (x103, y103, 26365), (x102, y102, 524287), (x81, y81, 8191)] 1501 x119 y119 5857
    (opens x119) (succProd x119) x119.prod (cands x119 5857) = true := by
  decide +kernel

theorem d119 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x119 y119 5857 → False :=
  chunk_sound C [(x118, y118, 7621), (x117, y117, 5857), (x116, y116, 8807), (x115, y115, 9397), (x114, y114, 9887), (x113, y113, 8191), (x110, y110, 11743), (x104, y104, 33023), (x103, y103, 26365), (x102, y102, 524287), (x81, y81, 8191)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d118 C
    · exact d117 C
    · exact d116 C
    · exact d115 C
    · exact d114 C
    · exact d113 C
    · exact d110 C
    · exact d104 C
    · exact d103 C
    · exact d102 C
    · exact d81 C) _ _ _ _ (by norm_num) c119

def x120 : List ℕ := [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y120 : List ℕ := [5503, 4943, 4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c120 : search [(x119, y119, 5857), (x77, y77, 6143), (x73, y73, 32761), (x72, y72, 131071), (x71, y71, 210943)] 1501 x120 y120 2929
    (opens x120) (succProd x120) x120.prod (cands x120 2929) = true := by
  decide +kernel

theorem d120 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x120 y120 2929 → False :=
  chunk_sound C [(x119, y119, 5857), (x77, y77, 6143), (x73, y73, 32761), (x72, y72, 131071), (x71, y71, 210943)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d119 C
    · exact d77 C
    · exact d73 C
    · exact d72 C
    · exact d71 C) _ _ _ _ (by norm_num) c120

def x121 : List ℕ := [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y121 : List ℕ := [4127, 3181, 2063, 1523, 1031, 887, 823, 761, 733, 617, 443, 383, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c121 : search [(x120, y120, 2929), (x66, y66, 5503)] 1501 x121 y121 2929
    (opens x121) (succProd x121) x121.prod (cands x121 2929) = true := by
  decide +kernel

theorem d121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x121 y121 2929 → False :=
  chunk_sound C [(x120, y120, 2929), (x66, y66, 5503)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d120 C
    · exact d66 C) _ _ _ _ (by norm_num) c121

def x122 : List ℕ := [262111, 131071, 94207, 9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y122 : List ℕ := [210943, 98047, 18793, 16381, 13183, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c122 : search [] 1501 x122 y122 262111
    (opens x122) (succProd x122) x122.prod (cands x122 262111) = true := by
  decide +kernel

theorem d122 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x122 y122 262111 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c122

def x123 : List ℕ := [98047, 9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y123 : List ℕ := [94207, 18793, 16381, 13183, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c123 : search [] 1501 x123 y123 98047
    (opens x123) (succProd x123) x123.prod (cands x123 98047) = true := by
  decide +kernel

theorem d123 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x123 y123 98047 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c123

def x124 : List ℕ := [94207, 9397, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y124 : List ℕ := [18793, 16381, 13183, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c124 : search [(x122, y122, 262111)] 1501 x124 y124 94207
    (opens x124) (succProd x124) x124.prod (cands x124 94207) = true := by
  decide +kernel

theorem d124 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x124 y124 94207 → False :=
  chunk_sound C [(x122, y122, 262111)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d122 C) _ _ _ _ (by norm_num) c124

def x125 : List ℕ := [2405791, 524287, 524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y125 : List ℕ := [4194271, 2025103, 1568767, 1048573, 281887, 98047, 94207, 16381, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c125 : search [] 1501 x125 y125 2405791
    (opens x125) (succProd x125) x125.prod (cands x125 2405791) = true := by
  decide +kernel

theorem d125 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x125 y125 2405791 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c125

def x126 : List ℕ := [524221, 262111, 131071, 75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y126 : List ℕ := [281887, 98047, 94207, 16381, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c126 : search [(x125, y125, 2405791)] 1501 x126 y126 524221
    (opens x126) (succProd x126) x126.prod (cands x126 524221) = true := by
  decide +kernel

theorem d126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x126 y126 524221 → False :=
  chunk_sound C [(x125, y125, 2405791)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d125 C) _ _ _ _ (by norm_num) c126

def x127 : List ℕ := [75181, 37591, 13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y127 : List ℕ := [98047, 94207, 16381, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c127 : search [(x126, y126, 524221)] 1501 x127 y127 75181
    (opens x127) (succProd x127) x127.prod (cands x127 75181) = true := by
  decide +kernel

theorem d127 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x127 y127 75181 → False :=
  chunk_sound C [(x126, y126, 524221)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d126 C) _ _ _ _ (by norm_num) c127

def x128 : List ℕ := [4194271, 1048573, 524287, 407221, 131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y128 : List ℕ := [1674271, 1568767, 281887, 98047, 94207, 13183, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c128 : search [] 1501 x128 y128 4194271
    (opens x128) (succProd x128) x128.prod (cands x128 4194271) = true := by
  decide +kernel

theorem d128 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x128 y128 4194271 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c128

def x129 : List ℕ := [524287, 407221, 131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y129 : List ℕ := [1048573, 281887, 98047, 94207, 13183, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c129 : search [] 1501 x129 y129 1048573
    (opens x129) (succProd x129) x129.prod (cands x129 1048573) = true := by
  decide +kernel

theorem d129 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x129 y129 1048573 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c129

def x130 : List ℕ := [131071, 52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y130 : List ℕ := [281887, 98047, 94207, 13183, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c130 : search [(x129, y129, 1048573), (x128, y128, 4194271)] 1501 x130 y130 262141
    (opens x130) (succProd x130) x130.prod (cands x130 262141) = true := by
  decide +kernel

theorem d130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x130 y130 262141 → False :=
  chunk_sound C [(x129, y129, 1048573), (x128, y128, 4194271)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d129 C
    · exact d128 C) _ _ _ _ (by norm_num) c130

def x131 : List ℕ := [52321, 26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y131 : List ℕ := [94207, 13183, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c131 : search [(x130, y130, 262141)] 1501 x131 y131 52321
    (opens x131) (succProd x131) x131.prod (cands x131 52321) = true := by
  decide +kernel

theorem d131 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x131 y131 52321 → False :=
  chunk_sound C [(x130, y130, 262141)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d130 C) _ _ _ _ (by norm_num) c131

def x132 : List ℕ := [94207, 75181, 37591, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y132 : List ℕ := [26161, 13183, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c132 : search [] 1501 x132 y132 94207
    (opens x132) (succProd x132) x132.prod (cands x132 94207) = true := by
  decide +kernel

theorem d132 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x132 y132 94207 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c132

def x133 : List ℕ := [26161, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y133 : List ℕ := [13183, 9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c133 : search [(x131, y131, 52321)] 1501 x133 y133 26161
    (opens x133) (succProd x133) x133.prod (cands x133 26161) = true := by
  decide +kernel

theorem d133 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x133 y133 26161 → False :=
  chunk_sound C [(x131, y131, 52321)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d131 C) _ _ _ _ (by norm_num) c133

def x134 : List ℕ := [13183, 8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y134 : List ℕ := [9397, 7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c134 : search [(x127, y127, 75181)] 1501 x134 y134 13183
    (opens x134) (succProd x134) x134.prod (cands x134 13183) = true := by
  decide +kernel

theorem d134 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x134 y134 13183 → False :=
  chunk_sound C [(x127, y127, 75181)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d127 C) _ _ _ _ (by norm_num) c134

def x135 : List ℕ := [8191, 5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y135 : List ℕ := [7621, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c135 : search [(x134, y134, 13183), (x133, y133, 26161), (x132, y132, 94207), (x124, y124, 94207), (x123, y123, 98047)] 1501 x135 y135 8191
    (opens x135) (succProd x135) x135.prod (cands x135 8191) = true := by
  decide +kernel

theorem d135 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x135 y135 8191 → False :=
  chunk_sound C [(x134, y134, 13183), (x133, y133, 26161), (x132, y132, 94207), (x124, y124, 94207), (x123, y123, 98047)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d134 C
    · exact d133 C
    · exact d132 C
    · exact d124 C
    · exact d123 C) _ _ _ _ (by norm_num) c135

def x136 : List ℕ := [13183, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y136 : List ℕ := [15823, 7621, 5503, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c136 : search [] 1501 x136 y136 13183
    (opens x136) (succProd x136) x136.prod (cands x136 13183) = true := by
  decide +kernel

theorem d136 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x136 y136 13183 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c136

def x137 : List ℕ := [15823, 9397, 8191, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y137 : List ℕ := [13183, 7621, 5503, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c137 : search [] 1501 x137 y137 15823
    (opens x137) (succProd x137) x137.prod (cands x137 15823) = true := by
  decide +kernel

theorem d137 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x137 y137 15823 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c137

def x138 : List ℕ := [383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y138 : List ℕ := [7621, 5503, 3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c138 : search [(x136, y136, 13183), (x137, y137, 15823)] 1501 x138 y138 6113
    (opens x138) (succProd x138) x138.prod (cands x138 6113) = true := by
  decide +kernel

theorem d138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x138 y138 6113 → False :=
  chunk_sound C [(x136, y136, 13183), (x137, y137, 15823)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d136 C
    · exact d137 C) _ _ _ _ (by norm_num) c138

def x139 : List ℕ := [5503, 383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y139 : List ℕ := [3181, 1531, 1471, 823, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c139 : search [(x135, y135, 8191)] 1501 x139 y139 5503
    (opens x139) (succProd x139) x139.prod (cands x139 5503) = true := by
  decide +kernel

theorem d139 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x139 y139 5503 → False :=
  chunk_sound C [(x135, y135, 8191)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d135 C) _ _ _ _ (by norm_num) c139

def x140 : List ℕ := [4194271, 524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y140 : List ℕ := [5840671, 5011927, 1696951, 1460167, 1048573, 699007, 524221, 404113, 37591, 16381, 9397, 5503, 3181, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c140 : search [] 1501 x140 y140 4194271
    (opens x140) (succProd x140) x140.prod (cands x140 4194271) = true := by
  decide +kernel

theorem d140 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x140 y140 4194271 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c140

def x141 : List ℕ := [524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y141 : List ℕ := [1696951, 1460167, 1048573, 699007, 524221, 404113, 37591, 16381, 9397, 5503, 3181, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c141 : search [(x140, y140, 4194271)] 1501 x141 y141 1048573
    (opens x141) (succProd x141) x141.prod (cands x141 1048573) = true := by
  decide +kernel

theorem d141 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x141 y141 1048573 → False :=
  chunk_sound C [(x140, y140, 4194271)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d140 C) _ _ _ _ (by norm_num) c141

def x142 : List ℕ := [524221, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y142 : List ℕ := [404113, 37591, 16381, 9397, 5503, 3181, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c142 : search [] 1501 x142 y142 524221
    (opens x142) (succProd x142) x142.prod (cands x142 524221) = true := by
  decide +kernel

theorem d142 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x142 y142 524221 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c142

def x143 : List ℕ := [131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y143 : List ℕ := [262111, 37591, 16381, 9397, 5503, 3181, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c143 : search [] 1501 x143 y143 131071
    (opens x143) (succProd x143) x143.prod (cands x143 131071) = true := by
  decide +kernel

theorem d143 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x143 y143 131071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c143

def x144 : List ℕ := [4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y144 : List ℕ := [3181, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c144 : search [(x143, y143, 131071), (x142, y142, 524221), (x141, y141, 1048573)] 1501 x144 y144 4933
    (opens x144) (succProd x144) x144.prod (cands x144 4933) = true := by
  decide +kernel

theorem d144 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x144 y144 4933 → False :=
  chunk_sound C [(x143, y143, 131071), (x142, y142, 524221), (x141, y141, 1048573)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d143 C
    · exact d142 C
    · exact d141 C) _ _ _ _ (by norm_num) c144

def x145 : List ℕ := [3181, 1471, 617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y145 : List ℕ := [2467, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c145 : search [] 1501 x145 y145 3181
    (opens x145) (succProd x145) x145.prod (cands x145 3181) = true := by
  decide +kernel

theorem d145 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x145 y145 3181 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c145

def x146 : List ℕ := [65983, 37591, 8191, 1471, 1031, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y146 : List ℕ := [16381, 9397, 887, 761, 617, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c146 : search [] 1501 x146 y146 65983
    (opens x146) (succProd x146) x146.prod (cands x146 65983) = true := by
  decide +kernel

theorem d146 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x146 y146 65983 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c146

def x147 : List ℕ := [1523, 1471, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y147 : List ℕ := [3181, 1103, 1031, 887, 761, 617, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c147 : search [] 1501 x147 y147 3045
    (opens x147) (succProd x147) x147.prod (cands x147 3045) = true := by
  decide +kernel

theorem d147 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x147 y147 3045 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c147

def x148 : List ℕ := [1471, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y148 : List ℕ := [1103, 1031, 887, 761, 617, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c148 : search [(x147, y147, 3045)] 1501 x148 y148 1471
    (opens x148) (succProd x148) x148.prod (cands x148 1471) = true := by
  decide +kernel

theorem d148 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x148 y148 1471 → False :=
  chunk_sound C [(x147, y147, 3045)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d147 C) _ _ _ _ (by norm_num) c148

def x149 : List ℕ := [1031, 823, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y149 : List ℕ := [887, 761, 617, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c149 : search [(x146, y146, 65983)] 1501 x149 y149 1031
    (opens x149) (succProd x149) x149.prod (cands x149 1031) = true := by
  decide +kernel

theorem d149 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x149 y149 1031 → False :=
  chunk_sound C [(x146, y146, 65983)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d146 C) _ _ _ _ (by norm_num) c149

def x150 : List ℕ := [127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y150 : List ℕ := [761, 617, 443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c150 : search [(x149, y149, 1031), (x148, y148, 1471)] 1501 x150 y150 505
    (opens x150) (succProd x150) x150.prod (cands x150 505) = true := by
  decide +kernel

theorem d150 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x150 y150 505 → False :=
  chunk_sound C [(x149, y149, 1031), (x148, y148, 1471)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d149 C
    · exact d148 C) _ _ _ _ (by norm_num) c150

def x151 : List ℕ := [617, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y151 : List ℕ := [443, 383, 367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c151 : search [(x144, y144, 4933), (x145, y145, 3181)] 1501 x151 y151 617
    (opens x151) (succProd x151) x151.prod (cands x151 617) = true := by
  decide +kernel

theorem d151 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x151 y151 617 → False :=
  chunk_sound C [(x144, y144, 4933), (x145, y145, 3181)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d144 C
    · exact d145 C) _ _ _ _ (by norm_num) c151

def x152 : List ℕ := [383, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y152 : List ℕ := [367, 257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c152 : search [(x139, y139, 5503), (x138, y138, 6113)] 1501 x152 y152 383
    (opens x152) (succProd x152) x152.prod (cands x152 383) = true := by
  decide +kernel

theorem d152 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x152 y152 383 → False :=
  chunk_sound C [(x139, y139, 5503), (x138, y138, 6113)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d139 C
    · exact d138 C) _ _ _ _ (by norm_num) c152

def x153 : List ℕ := [367, 127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y153 : List ℕ := [257, 191, 137, 73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c153 : search [(x121, y121, 2929)] 1501 x153 y153 367
    (opens x153) (succProd x153) x153.prod (cands x153 367) = true := by
  decide +kernel

theorem d153 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x153 y153 367 → False :=
  chunk_sound C [(x121, y121, 2929)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d121 C) _ _ _ _ (by norm_num) c153

def x154 : List ℕ := [127, 103, 43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y154 : List ℕ := [73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c154 : search [(x153, y153, 367), (x152, y152, 383), (x151, y151, 617), (x150, y150, 505)] 1501 x154 y154 127
    (opens x154) (succProd x154) x154.prod (cands x154 127) = true := by
  decide +kernel

theorem d154 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x154 y154 127 → False :=
  chunk_sound C [(x153, y153, 367), (x152, y152, 383), (x151, y151, 617), (x150, y150, 505)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d153 C
    · exact d152 C
    · exact d151 C
    · exact d150 C) _ _ _ _ (by norm_num) c154

def x155 : List ℕ := [43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y155 : List ℕ := [73, 47, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c155 : search [(x154, y154, 127)] 1501 x155 y155 43
    (opens x155) (succProd x155) x155.prod (cands x155 43) = true := by
  decide +kernel

theorem d155 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x155 y155 43 → False :=
  chunk_sound C [(x154, y154, 127)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d154 C) _ _ _ _ (by norm_num) c155

def x156 : List ℕ := [16381, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y156 : List ℕ := [18301, 13723, 9343, 7591, 3301, 2287, 1663, 1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c156 : search [] 1501 x156 y156 16381
    (opens x156) (succProd x156) x156.prod (cands x156 16381) = true := by
  decide +kernel

theorem d156 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x156 y156 16381 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c156

def x157 : List ℕ := [262111, 131071, 18541, 18301, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y157 : List ℕ := [524221, 146407, 16381, 13723, 9343, 7591, 3301, 2287, 1663, 1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c157 : search [] 1501 x157 y157 524221
    (opens x157) (succProd x157) x157.prod (cands x157 524221) = true := by
  decide +kernel

theorem d157 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x157 y157 524221 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c157

def x158 : List ℕ := [131071, 18541, 18301, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y158 : List ℕ := [16381, 13723, 9343, 7591, 3301, 2287, 1663, 1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c158 : search [(x157, y157, 524221)] 1501 x158 y158 131071
    (opens x158) (succProd x158) x158.prod (cands x158 131071) = true := by
  decide +kernel

theorem d158 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x158 y158 131071 → False :=
  chunk_sound C [(x157, y157, 524221)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d157 C) _ _ _ _ (by norm_num) c158

def x159 : List ℕ := [9343, 9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y159 : List ℕ := [7591, 3301, 2287, 1663, 1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c159 : search [] 1501 x159 y159 9343
    (opens x159) (succProd x159) x159.prod (cands x159 9343) = true := by
  decide +kernel

theorem d159 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x159 y159 9343 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c159

def x160 : List ℕ := [9151, 8191, 1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y160 : List ℕ := [7591, 3301, 2287, 1663, 1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c160 : search [(x159, y159, 9343), (x156, y156, 16381), (x158, y158, 131071)] 1501 x160 y160 9151
    (opens x160) (succProd x160) x160.prod (cands x160 9151) = true := by
  decide +kernel

theorem d160 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x160 y160 9151 → False :=
  chunk_sound C [(x159, y159, 9343), (x156, y156, 16381), (x158, y158, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d159 C
    · exact d156 C
    · exact d158 C) _ _ _ _ (by norm_num) c160

def x161 : List ℕ := [1471, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y161 : List ℕ := [3301, 2287, 1663, 1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c161 : search [(x160, y160, 9151)] 1501 x161 y161 2941
    (opens x161) (succProd x161) x161.prod (cands x161 2941) = true := by
  decide +kernel

theorem d161 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x161 y161 2941 → False :=
  chunk_sound C [(x160, y160, 9151)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d160 C) _ _ _ _ (by norm_num) c161

def x162 : List ℕ := [2161, 127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y162 : List ℕ := [2287, 1663, 1471, 1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c162 : search [] 1501 x162 y162 2161
    (opens x162) (succProd x162) x162.prod (cands x162 2161) = true := by
  decide +kernel

theorem d162 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x162 y162 2161 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c162

def x163 : List ℕ := [127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y163 : List ℕ := [1663, 1471, 1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c163 : search [(x162, y162, 2161)] 1501 x163 y163 1009
    (opens x163) (succProd x163) x163.prod (cands x163 1009) = true := by
  decide +kernel

theorem d163 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x163 y163 1009 → False :=
  chunk_sound C [(x162, y162, 2161)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d162 C) _ _ _ _ (by norm_num) c163

def x164 : List ℕ := [127, 73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y164 : List ℕ := [1033, 751, 571, 367, 103, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c164 : search [(x161, y161, 2941), (x163, y163, 1009)] 1501 x164 y164 1009
    (opens x164) (succProd x164) x164.prod (cands x164 1009) = true := by
  decide +kernel

theorem d164 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x164 y164 1009 → False :=
  chunk_sound C [(x161, y161, 2941), (x163, y163, 1009)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d161 C
    · exact d163 C) _ _ _ _ (by norm_num) c164

def x165 : List ℕ := [131071, 8191, 6007, 1627, 751, 367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y165 : List ℕ := [210943, 26161, 16381, 13183, 11743, 3253, 823, 733, 73, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c165 : search [] 1501 x165 y165 131071
    (opens x165) (succProd x165) x165.prod (cands x165 131071) = true := by
  decide +kernel

theorem d165 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x165 y165 131071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c165

def x166 : List ℕ := [6007, 1627, 751, 367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y166 : List ℕ := [3253, 823, 733, 73, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c166 : search [(x165, y165, 131071)] 1501 x166 y166 6007
    (opens x166) (succProd x166) x166.prod (cands x166 6007) = true := by
  decide +kernel

theorem d166 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x166 y166 6007 → False :=
  chunk_sound C [(x165, y165, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d165 C) _ _ _ _ (by norm_num) c166

def x167 : List ℕ := [367, 127, 103, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y167 : List ℕ := [733, 73, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c167 : search [(x166, y166, 6007)] 1501 x167 y167 733
    (opens x167) (succProd x167) x167.prod (cands x167 733) = true := by
  decide +kernel

theorem d167 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x167 y167 733 → False :=
  chunk_sound C [(x166, y166, 6007)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d166 C) _ _ _ _ (by norm_num) c167

def x168 : List ℕ := [73, 47, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y168 : List ℕ := [43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c168 : search [(x164, y164, 1009)] 1501 x168 y168 73
    (opens x168) (succProd x168) x168.prod (cands x168 73) = true := by
  decide +kernel

theorem d168 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x168 y168 73 → False :=
  chunk_sound C [(x164, y164, 1009)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d164 C) _ _ _ _ (by norm_num) c168

def x169 : List ℕ := [131071, 16381, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y169 : List ℕ := [74167, 66943, 26161, 18541, 13183, 11743, 9343, 823, 733, 47, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c169 : search [] 1501 x169 y169 131071
    (opens x169) (succProd x169) x169.prod (cands x169 131071) = true := by
  decide +kernel

theorem d169 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x169 y169 131071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c169

def x170 : List ℕ := [131071, 18541, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y170 : List ℕ := [210943, 66943, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c170 : search [] 1501 x170 y170 131071
    (opens x170) (succProd x170) x170.prod (cands x170 131071) = true := by
  decide +kernel

theorem d170 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x170 y170 131071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c170

def x171 : List ℕ := [52321, 26161, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y171 : List ℕ := [18541, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c171 : search [] 1501 x171 y171 52321
    (opens x171) (succProd x171) x171.prod (cands x171 52321) = true := by
  decide +kernel

theorem d171 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x171 y171 52321 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c171

def x172 : List ℕ := [8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y172 : List ℕ := [18541, 16381, 13183, 11743, 9343, 823, 733, 47, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c172 : search [(x171, y171, 52321)] 1501 x172 y172 16381
    (opens x172) (succProd x172) x172.prod (cands x172 16381) = true := by
  decide +kernel

theorem d172 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x172 y172 16381 → False :=
  chunk_sound C [(x171, y171, 52321)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d171 C) _ _ _ _ (by norm_num) c172

def x173 : List ℕ := [8191, 523, 367, 131, 127, 103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y173 : List ℕ := [823, 733, 47, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c173 : search [(x172, y172, 16381), (x170, y170, 131071), (x169, y169, 131071)] 1501 x173 y173 8191
    (opens x173) (succProd x173) x173.prod (cands x173 8191) = true := by
  decide +kernel

theorem d173 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x173 y173 8191 → False :=
  chunk_sound C [(x172, y172, 16381), (x170, y170, 131071), (x169, y169, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d172 C
    · exact d170 C
    · exact d169 C) _ _ _ _ (by norm_num) c173

def x174 : List ℕ := [103, 73, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y174 : List ℕ := [47, 43, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c174 : search [(x173, y173, 8191)] 1501 x174 y174 103
    (opens x174) (succProd x174) x174.prod (cands x174 103) = true := by
  decide +kernel

theorem d174 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x174 y174 103 → False :=
  chunk_sound C [(x173, y173, 8191)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d173 C) _ _ _ _ (by norm_num) c174

def x175 : List ℕ := [43, 37, 23, 19, 13, 11, 7, 5, 31, 61]
def y175 : List ℕ := [17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c175 : search [(x155, y155, 43), (x31, y31, 145), (x12, y12, 5857), (x11, y11, 1117)] 1501 x175 y175 43
    (opens x175) (succProd x175) x175.prod (cands x175 43) = true := by
  decide +kernel

theorem d175 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x175 y175 43 → False :=
  chunk_sound C [(x155, y155, 43), (x31, y31, 145), (x12, y12, 5857), (x11, y11, 1117)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d155 C
    · exact d31 C
    · exact d12 C
    · exact d11 C) _ _ _ _ (by norm_num) c175

def x176 : List ℕ := [131071, 26161, 8191, 6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y176 : List ℕ := [94207, 52321, 16381, 13183, 9661, 1471, 823, 367, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c176 : search [] 1501 x176 y176 131071
    (opens x176) (succProd x176) x176.prod (cands x176 131071) = true := by
  decide +kernel

theorem d176 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x176 y176 131071 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c176

def x177 : List ℕ := [8191, 6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y177 : List ℕ := [1471, 823, 367, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c177 : search [(x176, y176, 131071)] 1501 x177 y177 8191
    (opens x177) (succProd x177) x177.prod (cands x177 8191) = true := by
  decide +kernel

theorem d177 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x177 y177 8191 → False :=
  chunk_sound C [(x176, y176, 131071)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d176 C) _ _ _ _ (by norm_num) c177

def x178 : List ℕ := [5503, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y178 : List ℕ := [6007, 1471, 823, 367, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c178 : search [] 1501 x178 y178 5503
    (opens x178) (succProd x178) x178.prod (cands x178 5503) = true := by
  decide +kernel

theorem d178 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x178 y178 5503 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c178

def x179 : List ℕ := [6007, 4831, 751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y179 : List ℕ := [5503, 1471, 823, 367, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c179 : search [] 1501 x179 y179 6007
    (opens x179) (succProd x179) x179.prod (cands x179 6007) = true := by
  decide +kernel

theorem d179 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x179 y179 6007 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c179

def x180 : List ℕ := [751, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y180 : List ℕ := [1471, 823, 367, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c180 : search [(x178, y178, 5503), (x177, y177, 8191), (x179, y179, 6007)] 1501 x180 y180 751
    (opens x180) (succProd x180) x180.prod (cands x180 751) = true := by
  decide +kernel

theorem d180 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x180 y180 751 → False :=
  chunk_sound C [(x178, y178, 5503), (x177, y177, 8191), (x179, y179, 6007)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d178 C
    · exact d177 C
    · exact d179 C) _ _ _ _ (by norm_num) c180

def x181 : List ℕ := [2161, 823, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y181 : List ℕ := [1471, 751, 367, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c181 : search [] 1501 x181 y181 2161
    (opens x181) (succProd x181) x181.prod (cands x181 2161) = true := by
  decide +kernel

theorem d181 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x181 y181 2161 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c181

def x182 : List ℕ := [1471, 823, 151, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y182 : List ℕ := [751, 367, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c182 : search [] 1501 x182 y182 1471
    (opens x182) (succProd x182) x182.prod (cands x182 1471) = true := by
  decide +kernel

theorem d182 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x182 y182 1471 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c182

def x183 : List ℕ := [5503, 823, 751, 733, 607, 367, 127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y183 : List ℕ := [1213, 151, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c183 : search [] 1501 x183 y183 5503
    (opens x183) (succProd x183) x183.prod (cands x183 5503) = true := by
  decide +kernel

theorem d183 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x183 y183 5503 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c183

def x184 : List ℕ := [127, 103, 47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y184 : List ℕ := [151, 37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c184 : search [(x183, y183, 5503)] 1501 x184 y184 127
    (opens x184) (succProd x184) x184.prod (cands x184 127) = true := by
  decide +kernel

theorem d184 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x184 y184 127 → False :=
  chunk_sound C [(x183, y183, 5503)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d183 C) _ _ _ _ (by norm_num) c184

def x185 : List ℕ := [47, 43, 23, 19, 13, 11, 7, 5, 31, 61]
def y185 : List ℕ := [37, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c185 : search [(x184, y184, 127), (x182, y182, 1471), (x181, y181, 2161), (x180, y180, 751)] 1501 x185 y185 47
    (opens x185) (succProd x185) x185.prod (cands x185 47) = true := by
  decide +kernel

theorem d185 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x185 y185 47 → False :=
  chunk_sound C [(x184, y184, 127), (x182, y182, 1471), (x181, y181, 2161), (x180, y180, 751)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d184 C
    · exact d182 C
    · exact d181 C
    · exact d180 C) _ _ _ _ (by norm_num) c185

def x186 : List ℕ := [37, 23, 19, 13, 11, 7, 5, 31, 61]
def y186 : List ℕ := [17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c186 : search [(x175, y175, 43), (x168, y168, 73), (x167, y167, 733), (x174, y174, 103)] 1501 x186 y186 37
    (opens x186) (succProd x186) x186.prod (cands x186 37) = true := by
  decide +kernel

theorem d186 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x186 y186 37 → False :=
  chunk_sound C [(x175, y175, 43), (x168, y168, 73), (x167, y167, 733), (x174, y174, 103)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d175 C
    · exact d168 C
    · exact d167 C
    · exact d174 C) _ _ _ _ (by norm_num) c186

def x187 : List ℕ := [19, 13, 11, 7, 5, 31, 61]
def y187 : List ℕ := [23, 17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c187 : search [] 1501 x187 y187 19
    (opens x187) (succProd x187) x187.prod (cands x187 19) = true := by
  decide +kernel

theorem d187 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x187 y187 19 → False :=
  chunk_sound C [] (by simp) _ _ _ _ (by norm_num) c187

def x188 : List ℕ := [13, 11, 7, 5, 31, 61]
def y188 : List ℕ := [17, 3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c188 : search [(x187, y187, 19), (x186, y186, 37), (x185, y185, 47)] 1501 x188 y188 13
    (opens x188) (succProd x188) x188.prod (cands x188 13) = true := by
  decide +kernel

theorem d188 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x188 y188 13 → False :=
  chunk_sound C [(x187, y187, 19), (x186, y186, 37), (x185, y185, 47)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d187 C
    · exact d186 C
    · exact d185 C) _ _ _ _ (by norm_num) c188

def x189 : List ℕ := [13, 11, 7, 5, 31, 61]
def y189 : List ℕ := [3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c189 : search [(x188, y188, 13), (x7, y7, 37), (x0, y0, 2161), (x10, y10, 67)] 1501 x189 y189 13
    (opens x189) (succProd x189) x189.prod (cands x189 13) = true := by
  decide +kernel

theorem d189 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x189 y189 13 → False :=
  chunk_sound C [(x188, y188, 13), (x7, y7, 37), (x0, y0, 2161), (x10, y10, 67)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact d188 C
    · exact d7 C
    · exact d0 C
    · exact d10 C) _ _ _ _ (by norm_num) c189

def x190 : List ℕ := [11, 7, 5, 31, 61]
def y190 : List ℕ := [3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c190 : search [(x189, y189, 13)] 1501 x190 y190 11
    (opens x190) (succProd x190) x190.prod (cands x190 11) = true := by
  decide +kernel

theorem d190 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x190 y190 11 → False :=
  chunk_sound C [(x189, y189, 13)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d189 C) _ _ _ _ (by norm_num) c190

def x191 : List ℕ := [5, 31, 61]
def y191 : List ℕ := [3]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem c191 : search [(x190, y190, 11)] 1501 x191 y191 3
    (opens x191) (succProd x191) x191.prod (cands x191 3) = true := by
  decide +kernel

theorem d191 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P x191 y191 3 → False :=
  chunk_sound C [(x190, y190, 11)] (by
    intro X Y N hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩
    · exact d190 C) _ _ _ _ (by norm_num) c191

end OMA.P_Erdos1052_z3_e5_odd_frontier

open OMA.P_Erdos1052_z3_e5_odd_frontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one three_dvd_two_pow_add_one prime_dvd_prime_pow)


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨63, fun n h hS he hlo hodd _ _ _ => ?_⟩
  exfalso
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P
  generalize padicValNat 2 n = m at E hm hlo hodd
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 5) (by norm_num)) E
  have h3m : 3 ∣ 2 ^ m + 1 := three_dvd_two_pow_add_one hodd
  have h61d : 61 ∣ 1 + 3 ^ 5 := by norm_num
  have h61P := S7 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
  have h31P := S1 31 (by norm_num) (by norm_num) (hn3 (by norm_num)) 61 h61P (by norm_num)
  have hled : ¬ 3 ^ 5 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 * 3 ^ 5 ∣ (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) := by
      have e : (2 ^ m + 1) * (1 + 3 ^ 5) * ∏ p ∈ P, (p + 1) =
          (2 ^ m + 1) * (∏ p ∈ P, (p + 1)) * (1 + 3 ^ 5) := by ring
      rw [e]
      exact (Nat.mul_dvd_mul h3m hd).mul_right _
    rw [E] at h1
    have h2 : 3 ^ 5 * 3 ∣ 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 5 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 5 * ∏ p ∈ P, p := by ring
      rw [e, mul_comm (3 ^ 5) 3]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 5 : ℕ) = 244 := by norm_num
  have e2 : (3 ^ 5 : ℕ) = 243 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc61 := S8 61 (by norm_num) (by norm_num) (hn3 (by norm_num)) h61d
      led := hled
      hm := hm }
  have h5P := must_five hP h3P (by omega) E
  refine d191 C ⟨fun x hx => ?_, by decide +kernel, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [x191, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · simp only [y191, List.mem_singleton] at hy
    subst y
    exact h3P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)
