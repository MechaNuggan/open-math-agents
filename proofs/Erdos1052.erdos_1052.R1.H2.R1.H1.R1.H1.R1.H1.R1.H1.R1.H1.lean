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

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 1048576 ∣ padicValNat 2 n → 5 ∣ n →
    ¬7 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 1048576 ∣ padicValNat 2 n → 5 ∣ n →
    7 ∣ n → 19 ∣ n → padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 → 1048576 ∣ padicValNat 2 n → 5 ∣ n →
    7 ∣ n → ¬19 ∣ n → (∃ q : ℕ, q.Prime ∧ q ∣ n ∧ 19 < q ∧ 5 ∣ q+1) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨A,x⟩ ⟨B,y⟩ ⟨C,z⟩
  refine ⟨max 9 (max A (max B C)), ?_⟩
  intro n h iff3 he hd
  by_cases small : padicValNat 2 n ≤ 9
  · exact small.trans (le_max_left _ _)
  have hm : 10 ≤ padicValNat 2 n := by omega
  have hn0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬2 ≤ n.factorization r := fun hh =>
      hr3 ((iff3 r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hp,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h3pf (by decide) hs
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  have five := must_five hp (by simp) hm E
  have hn5 := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp five).1)
  by_cases h7 : 7 ∣ n
  · by_cases h19 : 19 ∣ n
    · exact (y n h iff3 he hd hn5 h7 h19).trans (((le_max_left B C).trans (le_max_right A _)).trans (le_max_right 9 _))
    · have hs5 : ¬5 ∣ 2^(padicValNat 2 n)+1 := by
        obtain ⟨k,hk⟩ := (show 4 ∣ padicValNat 2 n from dvd_trans (by decide : 4 ∣ 1048576) hd)
        have hmod : (2^(padicValNat 2 n))%5 = 1 := by rw [hk,pow_mul,Nat.pow_mod]; norm_num
        omega
      have hprod := Finset.dvd_prod_of_mem (fun p : ℕ => p) five
      have hleft := hprod.mul_left (2^(padicValNat 2 n+1)*3^5)
      rw [← E] at hleft
      have prime5 : Nat.Prime 5 := by decide
      rcases prime5.dvd_mul.mp hleft with hx|hx
      · rcases prime5.dvd_mul.mp hx with hfirst|hsecond
        · exact (hs5 hfirst).elim
        · norm_num at hsecond
      · obtain ⟨q,hq,hq5⟩ := (Prime.dvd_finsetProd_iff prime5.prime _).mp hx
        have hqp := (hp q hq).1
        have hqn := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
        have hbig : 19 < q := by
          by_contra! hl
          interval_cases q <;> first | (norm_num at hqp;done) | omega | contradiction
        exact (z n h iff3 he hd hn5 h7 h19 ⟨q,hqp,hqn,hbig,hq5⟩).trans
          (((le_max_right B C).trans (le_max_right A _)).trans (le_max_right 9 _))
  · exact (x n h iff3 he hd hn5 h7).trans ((le_max_left A _).trans (le_max_right 9 _))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R2

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list that are at most `N`. -/
def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time, so that the kernel
does the arithmetic on numerals). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

/-- A certificate that the number `v` is not prime: a small proper factor, or the failure of Fermat's test to the
base 2 or 3. -/
def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))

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

set_option maxRecDepth 4096 in
private theorem mersenne_small : ∀ k : Fin 31,
    let p := (2 : ℕ)^k.val - 1
    p ∈ ({3,7,31,127,8191,131071,524287} : Finset ℕ) ∨ ¬p.Prime := by
  decide +kernel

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

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold comp
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 256 ^ 8 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 8 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 8 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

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
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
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
