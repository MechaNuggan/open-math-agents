import OMAStatements.S_mo_132269

-- Problem: An elementary expression for $_3F_2(1,1,9/4;2,2;-1)$
-- Upstream: formal-conjectures statements/mo-132269.lean:0 (declaration OMA.S_mo_132269.main)
-- Credit: @MechaNuggan (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Set Topology
open scoped BigOperators
open OMA.S_mo_132269 (term closedForm)

namespace OMA.Hypergeom

private noncomputable def coeff (n : ℕ) : ℝ :=
  (descPochhammer ℝ n).eval (-(5/4:ℝ)) / n.factorial

private lemma coeff_zero : coeff 0 = 1 := by simp [coeff]

private lemma coeff_succ (n : ℕ) :
    coeff (n+1) = -(n+5/4)/(n+1)*coeff n := by
  unfold coeff
  rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_natCast, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp
  ring

private lemma coeff_gamma (n : ℕ) :
    coeff n = (-1:ℝ)^n * Real.Gamma (5/4+n) /
      (Real.Gamma (5/4) * n.factorial) := by
  have hG : Real.Gamma (5/4:ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  induction n with
  | zero => simp [coeff_zero, hG]
  | succ n ih =>
    rw [coeff_succ, ih, Nat.cast_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hArg : (5/4:ℝ)+(↑n+1) = (5/4+↑n)+1 := by ring
    rw [hArg,Real.Gamma_add_one (by positivity : (5/4:ℝ)+(n:ℝ)≠0)]
    have hf : (n.factorial:ℝ)≠0 := by positivity
    have hn : (n:ℝ)+1≠0 := by positivity
    field_simp
    ring

private lemma term_coeff (n : ℕ) :
    term (n+1) = (Real.Gamma (1/4)/4) * (coeff (n+1) / (n+1 : ℝ)) := by
  unfold term
  rw [coeff_gamma, Nat.cast_succ, Real.Gamma_nat_eq_factorial,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hG : Real.Gamma (1/4:ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG' : Real.Gamma (5/4:ℝ) = (1/4)*Real.Gamma (1/4) := by
    rw [show (5/4:ℝ)=1/4+1 by norm_num, Real.Gamma_add_one (by norm_num : (1/4:ℝ)≠0)]
  rw [hG']
  have hf : (n.factorial:ℝ)≠0 := by positivity
  have hn : (n:ℝ)+1≠0 := by positivity
  field_simp
  ring

private lemma coeff_sq_bound (n : ℕ) : (coeff (n+1))^2 ≤ (25/16:ℝ)*(n+1) := by
  induction n with
  | zero => norm_num [coeff_succ,coeff_zero]
  | succ n ih =>
    let x : ℝ := n+1
    have hx : 0≤x := by dsimp [x]; positivity
    have hx1 : 0<x+1 := by linarith
    have hrat : (x+5/4)^2*x ≤ (x+1)^3 := by
      nlinarith [sq_nonneg x]
    have hmul := mul_le_mul_of_nonneg_left ih (sq_nonneg (x+5/4))
    have hmul' := mul_le_mul_of_nonneg_left hrat (show (0:ℝ)≤25/16 by norm_num)
    rw [coeff_succ]
    push_cast at *
    change (-(x+5/4)/(x+1)*coeff (n+1))^2 ≤ (25/16:ℝ)*(x+1)
    rw [mul_pow,div_pow,neg_sq,div_mul_eq_mul_div₀]
    apply (div_le_iff₀ (sq_pos_of_pos hx1)).mpr
    change (x+5/4)^2*(coeff (n+1))^2 ≤ (25/16:ℝ)*(x+1)*(x+1)^2
    nlinarith

private lemma coeff_end_tendsto :
    Tendsto (fun n : ℕ => |coeff (n+1)| / (n+1:ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)+1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ => (5/4:ℝ) / Real.sqrt ((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hs).const_mul (5/4:ℝ)
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) hlim
  have hx : 0<(n:ℝ)+1 := by positivity
  have hy : 0<Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.2 hx
  have hs := Real.sq_sqrt hx.le
  have hc := coeff_sq_bound n
  have habs : |coeff (n+1)| ≤ (5/4)*Real.sqrt ((n:ℝ)+1) := by
    apply le_of_not_gt
    intro h
    have hsq := mul_self_lt_mul_self (by positivity : (0:ℝ)≤(5/4)*Real.sqrt ((n:ℝ)+1)) h
    rw [←pow_two,←pow_two,mul_pow,sq_abs,hs] at hsq
    linarith
  apply (div_le_div_iff₀ hx hy).mpr
  have hm := mul_le_mul_of_nonneg_right habs hy.le
  nlinarith

private noncomputable def primitiveCore (u : ℝ) : ℝ :=
  4/u - 2*Real.log (u+1) - Real.log (u^2+1) + 2*Real.arctan u

private noncomputable def primitive (x : ℝ) : ℝ :=
  primitiveCore (x ^ (1/4:ℝ))

private lemma primitiveCore_deriv {u : ℝ} (hu : 1<u) :
    HasDerivAt primitiveCore (4*((u^5)⁻¹-1)*u^3/(u^4-1)) u := by
  have hpos : 0<u := by linarith
  have hone : u+1≠0 := by positivity
  have hs : u^2+1≠0 := by positivity
  have h₁ := (hasDerivAt_inv hpos.ne').const_mul (4:ℝ)
  have h₂ := ((Real.hasDerivAt_log hone).comp u ((hasDerivAt_id u).add_const 1)).const_mul (2:ℝ)
  have h₃ := (Real.hasDerivAt_log hs).comp u ((hasDerivAt_pow 2 u).add_const 1)
  have h₄ := (Real.hasDerivAt_arctan u).const_mul (2:ℝ)
  have hd := ((h₁.sub h₂).sub h₃).add h₄
  have hu4 : 1 < u^4 := by
    have hh := pow_lt_pow_left₀ hu (by norm_num : (0:ℝ)≤1) (by decide : (4:ℕ)≠0)
    simpa using hh
  convert hd using 1
  · ext v
    simp [primitiveCore,div_eq_mul_inv]
  · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp [hpos.ne',show u^4-1≠0 by linarith]
    ring

private lemma fourth_root_pow (x : ℝ) (hx : 0≤x) :
    (x ^ (1/4:ℝ))^4 = x := by
  rw [← Real.rpow_mul_natCast hx, show (1/4:ℝ)*(4:ℕ) = 1 by norm_num, Real.rpow_one]

private lemma primitive_deriv {x : ℝ} (hx : 1<x) :
    HasDerivAt primitive ((x ^ (-(5/4):ℝ)-1)/(x-1)) x := by
  let u : ℝ := x^(1/4:ℝ)
  have hxp : 0<x := by linarith
  have hxp' : x≠0 := hxp.ne'
  have hup : 0<u := Real.rpow_pos_of_pos hxp _
  have hu : 1<u := by
    simpa [u] using Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1) hx (by norm_num : (0:ℝ)<1/4)
  have hroot : u^4=x := fourth_root_pow x hxp.le
  have h5 : x ^ (-(5/4):ℝ) = (u^5)⁻¹ := by
    dsimp [u]
    rw [Real.rpow_neg hxp.le, show (5/4:ℝ) = (1/4:ℝ)*(5:ℕ) by norm_num,
      Real.rpow_mul_natCast hxp.le]
  have h3 : x ^ ((1/4:ℝ)-1) = (u^3)⁻¹ := by
    dsimp [u]
    rw [show (1/4:ℝ)-1 = -((1/4:ℝ)*(3:ℕ)) by norm_num, Real.rpow_neg hxp.le,
      Real.rpow_mul_natCast hxp.le]
  have h := (primitiveCore_deriv hu).comp x
    (Real.hasDerivAt_rpow_const (p := (1/4:ℝ)) (Or.inl hxp'))
  change HasDerivAt primitive _ x at h
  rw [h3,hroot] at h
  convert h using 1
  rw [h5]
  field_simp [hup.ne',show x-1≠0 by linarith]
  ring

private lemma primitive_cont : ContinuousOn primitive (Icc (1:ℝ) 2) := by
  intro x hx
  have hx0 : 0<x := by linarith [hx.1]
  have hp : 0<x^(1/4:ℝ) := Real.rpow_pos_of_pos hx0 _
  unfold primitive primitiveCore
  fun_prop (disch := positivity)

private noncomputable def sumPrimitive (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, (coeff i / i) * (x-1)^i

private lemma partial_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (sumPrimitive n)
      (∑ i ∈ Finset.Icc 1 n, coeff i * (x-1)^(i-1)) x := by
  unfold sumPrimitive
  apply HasDerivAt.fun_sum
  intro i hi
  have hi' : (i:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1)
  have h := (((hasDerivAt_id x).sub_const 1).pow i).const_mul (coeff i / i)
  convert h using 1
  · ext y
    rfl
  · simp only [id_eq, mul_one]
    field_simp

private lemma partial_cont (n : ℕ) : Continuous (sumPrimitive n) := by
  unfold sumPrimitive
  fun_prop

private lemma taylor_bound (n : ℕ) {x : ℝ} (hx : 1<x) :
    |x ^ (-(5/4):ℝ) - ∑ i ∈ Finset.range (n+1), coeff i * (x-1)^i| ≤
      |coeff (n+1)| * (x-1)^(n+1) := by
  let F : ℝ → ℝ := fun y => y^(-(5/4):ℝ)
  have hne : (1:ℝ)≠x := by linarith
  have hdiff : ContDiffOn ℝ (n+1) F (uIcc 1 x) := by
    intro y hy
    rw [uIcc_of_le hx.le] at hy
    have hpos : 0<y := by linarith [hy.1]
    exact (Real.contDiffAt_rpow_const_of_ne hpos.ne').contDiffWithinAt
  obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hdiff
  rw [uIoo_of_le hx.le] at hy
  have H (i : ℕ) (z : ℝ) : iteratedDeriv i F z =
      (descPochhammer ℝ i).eval (-(5/4:ℝ)) * z ^ (-(5/4:ℝ)-i) := by
    rw [iteratedDeriv_eq_iterate]
    exact Real.iter_deriv_rpow_const _ _ _
  have hpoly : taylorWithinEval F n (uIcc 1 x) 1 x =
      ∑ i ∈ Finset.range (n+1), coeff i * (x-1)^i := by
    rw [taylor_within_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      (Real.contDiffAt_rpow_const_of_ne (by norm_num : (1:ℝ)≠0))
      (left_mem_uIcc : (1:ℝ)∈uIcc 1 x),H]
    simp [coeff,div_eq_mul_inv,smul_eq_mul,mul_left_comm,mul_comm]
  rw [hpoly,H] at he
  have hcoeff : F x - (∑ i ∈ Finset.range (n+1), coeff i * (x-1)^i) =
      coeff (n+1) * y^(-(5/4:ℝ)-(n+1:ℕ)) * (x-1)^(n+1) := by
    rw [he,coeff]
    ring
  change |F x - _| ≤ _
  rw [hcoeff,abs_mul,abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (by linarith [hy.1]) _),
    abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.le) _)]
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos hy.1.le
    (by push_cast; linarith [Nat.cast_nonneg (R := ℝ) n] : -(5/4:ℝ)-(n+1:ℕ)≤0)
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _) hpow) (pow_nonneg (sub_nonneg.mpr hx.le) _)

private lemma derivative_error (n : ℕ) {x : ℝ} (hx : 1<x) :
    |(∑ i ∈ Finset.Icc 1 n, coeff i*(x-1)^(i-1)) -
      (x^(-(5/4):ℝ)-1)/(x-1)| ≤ |coeff (n+1)|*(x-1)^n := by
  have ht := taylor_bound n hx
  have hx0 : 0<x-1 := sub_pos.mpr hx
  have hrange : insert 0 (Finset.Icc 1 n) = Finset.range (n+1) := by
    ext i
    simp [Finset.mem_Icc]
    omega
  rw [← hrange, Finset.sum_insert (by simp), coeff_zero, pow_zero, mul_one, pow_succ] at ht
  rw [abs_sub_comm] at ht
  have heq :
      ((∑ i ∈ Finset.Icc 1 n, coeff i*(x-1)^(i-1)) -
        (x^(-(5/4):ℝ)-1)/(x-1)) * (x-1) =
      1 + (∑ i ∈ Finset.Icc 1 n, coeff i*(x-1)^i) - x^(-(5/4):ℝ) := by
    rw [sub_mul, div_mul_cancel₀ _ hx0.ne', Finset.sum_mul]
    have hs : ∑ i ∈ Finset.Icc 1 n, coeff i*(x-1)^(i-1)*(x-1) =
        ∑ i ∈ Finset.Icc 1 n, coeff i*(x-1)^i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1]
    rw [hs]
    ring
  apply (mul_le_mul_iff_of_pos_right hx0).mp
  calc
    _ = |((∑ i ∈ Finset.Icc 1 n, coeff i*(x-1)^(i-1)) -
          (x^(-(5/4):ℝ)-1)/(x-1)) * (x-1)| := by
            rw [abs_mul,abs_of_nonneg hx0.le]
    _ = |1 + (∑ i ∈ Finset.Icc 1 n, coeff i*(x-1)^i) - x^(-(5/4):ℝ)| := congrArg abs heq
    _ ≤ _ := by simpa [mul_assoc] using ht

private lemma partial_error (n : ℕ) :
    |sumPrimitive n 2 - (primitive 2-primitive 1)| ≤ |coeff (n+1)|/(n+1:ℝ) := by
  let E : ℝ → ℝ := fun x => sumPrimitive n x - (primitive x-primitive 1)
  let C : ℝ := |coeff (n+1)|/(n+1:ℝ)
  let W : ℝ → ℝ := fun x => C*(x-1)^(n+1)
  have e₁ : E 1 = 0 := by
    simp only [E,sub_self,sub_zero,sumPrimitive]
    apply Finset.sum_eq_zero
    intro i hi
    rw [zero_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1),mul_zero]
  have w₁ : W 1 = 0 := by simp [W]
  have w₂ : W 2 = C := by norm_num [W]
  have hcE : ContinuousOn E (Icc (1:ℝ) 2) :=
    (partial_cont n).continuousOn.sub (primitive_cont.sub continuousOn_const)
  have hcW : Continuous W := by fun_prop
  have hE (x : ℝ) (hx : 1<x) : HasDerivAt E
      ((∑ i ∈ Finset.Icc 1 n, coeff i*(x-1)^(i-1)) -
        (x^(-(5/4):ℝ)-1)/(x-1)) x :=
    (partial_deriv n x).sub ((primitive_deriv hx).sub_const _)
  have hW (x : ℝ) : HasDerivAt W (|coeff (n+1)|*(x-1)^n) x := by
    have h := (((hasDerivAt_id x).sub_const 1).pow (n+1)).const_mul C
    convert h using 1
    · ext y
      rfl
    · simp only [C, Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel, id_eq,mul_one]
      have hn : (n:ℝ)+1≠0 := by positivity
      field_simp
  have hminus : MonotoneOn (fun x => W x - E x) (Icc (1:ℝ) 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hcW.continuousOn.sub hcE)
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hW x).sub (hE x hx.1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [((hW x).sub (hE x hx.1)).deriv]
      exact sub_nonneg.mpr (le_abs_self _ |>.trans (derivative_error n hx.1))
  have hplus : MonotoneOn (fun x => W x + E x) (Icc (1:ℝ) 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hcW.continuousOn.add hcE)
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hW x).add (hE x hx.1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [((hW x).add (hE x hx.1)).deriv]
      have h := (abs_le.mp (derivative_error n hx.1)).1
      linarith
  have h1 : (1:ℝ)∈Icc 1 2 := by norm_num
  have h2 : (2:ℝ)∈Icc 1 2 := by norm_num
  have hm := hminus h1 h2 (by norm_num)
  have hp := hplus h1 h2 (by norm_num)
  change |E 2|≤C
  rw [abs_le]
  constructor <;> dsimp only at hm hp <;> rw [w₁,e₁,w₂] at hm hp <;> linarith

private lemma partial_limit :
    Tendsto (fun n => sumPrimitive n 2) atTop (𝓝 (primitive 2-primitive 1)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
    simpa [Real.norm_eq_abs] using partial_error n) coeff_end_tendsto

private lemma term_sum_relation (N : ℕ) :
    (∑ i ∈ Finset.Icc 1 N, term i) = (Real.Gamma (1/4)/4)*sumPrimitive N 2 := by
  unfold sumPrimitive
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  cases i with
  | zero => simp at hi
  | succ j =>
    rw [term_coeff]
    norm_num [Nat.cast_succ]

private noncomputable def doubling (x : ℝ) : ℝ := 2*x/(1-x^2)

private lemma doubling_control {x : ℝ} (hx : 0<x) (hhalf : x≤1/2) :
    0<doubling x ∧ doubling x<3*x := by
  have hx2 : x^2≤1/4 := by nlinarith
  have hden : 0<1-x^2 := by linarith
  refine ⟨div_pos (by positivity) hden,?_⟩
  unfold doubling
  apply (div_lt_iff₀ hden).mpr
  have hm := mul_le_mul_of_nonneg_right (show (3/4:ℝ)≤1-x^2 by linarith)
    (show 0≤3*x by positivity)
  nlinarith

private lemma angle_identity (r : ℝ) (hr : 1<r) (h6 : r<6/5) (h4 : r^4=2) :
    8*(Real.arctan r-Real.arctan 1) =
      Real.arctan (24*Real.sqrt (49291*r^2-13260)/6913) := by
  let v := (r-1)/(r+1)
  let d₁ := doubling v
  let d₂ := doubling d₁
  have hr0 : 0<r := by linarith
  have hr1 : 0<r+1 := by positivity
  have hbase : Real.arctan r-Real.arctan 1 = Real.arctan v := by
    have hv : v*1<1 := by
      dsimp [v]
      rw [mul_one,div_lt_iff₀ hr1]
      linarith
    rw [sub_eq_iff_eq_add,Real.arctan_add hv]
    congr 1
    dsimp [v]
    have hd : 1-(r-1)/(r+1)*1≠0 := by
      rw [mul_one]
      apply sub_ne_zero.mpr
      intro h
      have hh := (div_eq_iff hr1.ne').mp h.symm
      linarith
    field_simp [hr1.ne',hd]
    ring
  have hv : 0<v := div_pos (sub_pos.mpr hr) hr1
  have hv₁ : v<1/10 := by
    dsimp [v]
    apply (div_lt_iff₀ hr1).mpr
    linarith
  have hd1 := doubling_control hv (by linarith : v≤1/2)
  have hd1pos : 0<d₁ := hd1.1
  have hd1b : d₁<3/10 := by change doubling v<_; linarith [hd1.2]
  have hd2 := doubling_control hd1pos (by linarith : d₁≤1/2)
  have hd2pos : 0<d₂ := hd2.1
  have hd2b : d₂<9/10 := by change doubling d₁<_; linarith [hd2.2]
  have ha₁ : 2*Real.arctan v=Real.arctan d₁ :=
    Real.two_mul_arctan (by linarith) (by linarith)
  have ha₂ : 2*Real.arctan d₁=Real.arctan d₂ :=
    Real.two_mul_arctan (by linarith) (by linarith)
  have ha₃ : 2*Real.arctan d₂=Real.arctan (doubling d₂) :=
    Real.two_mul_arctan (by linarith) (by linarith)
  have h1 : d₁ = (r^2-1)/(2*r) := by
    have hvden : 1-v^2≠0 := by nlinarith
    dsimp only [d₁,doubling]
    have aux : 1-v^2 = (4*r)/(r+1)^2 := by
      dsimp [v]
      field_simp [hr1.ne']
      ring
    rw [aux]
    dsimp [v]
    field_simp [hr0.ne',hr1.ne']
    ring
  have hD : 0<6*r^2-3 := by nlinarith
  have h2 : d₂ = (4*r*(r^2-1))/(6*r^2-3) := by
    change doubling d₁ = _
    rw [doubling,h1]
    have auxNumer : (2*r)^2-(r^2-1)^2 = 6*r^2-3 := by
      linear_combination -h4
    have aux : 1-((r^2-1)/(2*r))^2 = (6*r^2-3)/(4*r^2) := by
      calc
        _ = ((2*r)^2-(r^2-1)^2)/(2*r)^2 := by field_simp [hr0.ne']; ring
        _ = _ := by rw [auxNumer]; congr 1; ring
    rw [aux]
    field_simp [hr0.ne',hD.ne']
    ring
  have hden : 0<145-84*r^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h6.le) (show 0≤r+6/5 by positivity)]
  have h3 : doubling d₂ = 24*r*(5-3*r^2)/(145-84*r^2) := by
    let A := 4*r*(r^2-1)
    let D := 6*r^2-3
    have hnum : 2*A*D = 24*r*(5-3*r^2) := by
      dsimp [A,D]
      linear_combination 48*r*h4
    have hd2 : D^2-A^2 = 145-84*r^2 := by
      dsimp [A,D]
      linear_combination (68-16*r^2)*h4
    have hd : D ≠ 0 := hD.ne'
    have hdn : D^2-A^2≠0 := by rw [hd2]; exact hden.ne'
    rw [doubling,h2]
    change 2*(A/D)/(1-(A/D)^2) = _
    have aux : 1-(A/D)^2 = (D^2-A^2)/D^2 := by field_simp [hd]; ring
    rw [aux]
    calc
      _ = (2*A*D)/(D^2-A^2) := by field_simp [hd,hdn]; ring
      _ = _ := by rw [hnum,hd2]
  have hrat : 24*r*(5-3*r^2)/(145-84*r^2) =
      24*(r*(221-15*r^2))/6913 := by
    have heq : (r*(5-3*r^2))*6913=(r*(221-15*r^2))*(145-84*r^2) := by
      linear_combination -1260*r*h4
    apply (div_eq_div_iff hden.ne' (by norm_num : (6913:ℝ)≠0)).mpr
    linear_combination 24*heq
  have hrad : 49291*r^2-13260 = (r*(221-15*r^2))^2 := by
    linear_combination (6630-225*r^2)*h4
  have hs : Real.sqrt (49291*r^2-13260) = r*(221-15*r^2) := by
    rw [hrad,Real.sqrt_sq_eq_abs,abs_of_nonneg]
    apply mul_nonneg hr0.le
    nlinarith [mul_nonneg (sub_nonneg.mpr h6.le) (show 0≤r+6/5 by positivity)]
  rw [hbase,hs,← hrat,← h3,← ha₃]
  rw [← ha₂,← ha₁]
  ring

private lemma logarithm_identity (r : ℝ) (hr : 0<r) (h4 : r^4=2) :
    4*(2*(Real.log (r+1)-Real.log 2) + (Real.log (r^2+1)-Real.log 2)) =
      Real.log ((24*Real.sqrt (69708+49291*r^2)+3168*r^2+4481)/4096) := by
  have hs : 69708+49291*r^2=(157*r+111*r^3)^2 := by
    linear_combination -(34854+12321*r^2)*h4
  have hs' : Real.sqrt (69708+49291*r^2)=157*r+111*r^3 := by
    rw [hs,Real.sqrt_sq_eq_abs,abs_of_nonneg (by positivity)]
  have hprod : (r+1)^8*(r^2+1)^4=
      24*(157*r+111*r^3)+3168*r^2+4481 := by
    linear_combination
      (2240+1880*r+1568*r^2+1288*r^3+1026*r^4+776*r^5+544*r^6+
      344*r^7+190*r^8+88*r^9+32*r^10+8*r^11+r^12)*h4
  rw [hs',←hprod,Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    show (4096:ℝ)=(2:ℝ)^12 by norm_num,Real.log_pow]
  push_cast
  ring

private lemma primitive_exact :
    (Real.Gamma (1/4)/4)*(primitive 2-primitive 1) = closedForm := by
  let r : ℝ := (2:ℝ)^(1/4:ℝ)
  have h4 : r^4=2 := fourth_root_pow 2 (by norm_num)
  have h0 : 0<r := by dsimp [r]; positivity
  have hr : 1<r := (pow_lt_pow_iff_left₀ (by norm_num) h0.le (by decide : (4:ℕ)≠0)).mp (by rw [h4]; norm_num)
  have hr6 : r<6/5 := (pow_lt_pow_iff_left₀ h0.le (by norm_num) (by decide : (4:ℕ)≠0)).mp (by rw [h4]; norm_num)
  have hr2 : Real.sqrt 2 = r^2 := by
    rw [Real.sqrt_eq_rpow]
    change (2:ℝ)^(1/2:ℝ) = ((2:ℝ)^(1/4:ℝ))^2
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    congr 1
    norm_num
  have h8 : (8:ℝ)^(1/4:ℝ)=2/r := by
    have ha : (0:ℝ)<(8:ℝ)^(1/4:ℝ) := by positivity
    have hb : (0:ℝ)<2/r := by positivity
    apply (pow_left_inj₀ ha.le hb.le (by decide : (4:ℕ)≠0)).mp
    rw [fourth_root_pow 8 (by norm_num),div_pow,h4]
    norm_num
  have ha := angle_identity r hr hr6 h4
  have hl := logarithm_identity r h0 h4
  unfold closedForm
  rw [hr2,h8,←ha,←hl]
  change (Real.Gamma (1/4)/4)*(primitiveCore r-primitiveCore ((1:ℝ)^(1/4:ℝ))) = _
  rw [Real.one_rpow]
  unfold primitiveCore
  norm_num
  ring

end OMA.Hypergeom

theorem OMA.solution : type_of% @OMA.S_mo_132269.main := by
  change Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, term n) atTop (𝓝 closedForm)
  simp_rw [OMA.Hypergeom.term_sum_relation]
  rw [← OMA.Hypergeom.primitive_exact]
  exact OMA.Hypergeom.partial_limit.const_mul (Real.Gamma (1/4)/4)
