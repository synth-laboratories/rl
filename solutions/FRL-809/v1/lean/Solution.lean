import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # H19-01: Smooth Interpolating Last-Iterate SGD & Random Convex POCS (Theorems A1-A4, Prop B0, Theorems B2-B3) -/

open scoped RealInnerProductSpace BigOperators

namespace H19_01

open Finset Real

abbrev ES:=EuclideanSpace ℝ
abbrev E2:=ES (Fin 2)
noncomputable abbrev es {ι : Type*} [Fintype ι] [DecidableEq ι] (i:ι) (c:ℝ):ES ι:=EuclideanSpace.single i c
lemma ml {a b c:ℝ} (h:a<=b) (hc:0<=c):c*a<=c*b:=mul_le_mul_of_nonneg_left h hc
lemma mr {a b c:ℝ} (h:a<=b) (hc:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
lemma dl {a b c:ℝ} (ha:0<=a) (hb:0<b) (h:b<=c):a/c<=a/b:=div_le_div_of_nonneg_left ha hb h
lemma dr {a b c:ℝ} (h:a<=b) (hc:0<=c):a/c<=b/c:=div_le_div_of_nonneg_right h hc
lemma pl {a b:ℝ} (ha:0<=a) (h:a<=b) (n:ℕ):a^n<=b^n:=pow_le_pow_left₀ ha h n
lemma q0 {n:ℕ} (h:0<n):(0:ℝ)<n:=Nat.cast_pos.mpr h
lemma q1 (n:ℕ):(0:ℝ)<=n:=Nat.cast_nonneg n
lemma q2 {a b:ℕ} (h:a<=b):(a:ℝ)<=b:=Nat.cast_le.mpr h
lemma q3 {a b:ℕ} (h:b<=a):((a - b:ℕ):ℝ)=a - b:=Nat.cast_sub h
lemma q4 {f f':ℝ->ℝ} {a b:ℝ} (hd:∀ x∈Set.Icc a b,HasDerivAt f (f' x) x) (h:∀ x∈Set.Ioo a b,0<=f' x):MonotoneOn f (Set.Icc a b):= monotoneOn_of_deriv_nonneg (convex_Icc a b) (λ x hx=>(hd x hx).continuousAt.continuousWithinAt) (λ x hx=>(hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) (λ x hx=>by rw[interior_Icc] at hx;rw[(hd x ⟨hx.1.le,hx.2.le⟩).deriv];exact h x hx)
lemma q5 {f f':ℝ->ℝ} {a b:ℝ} (hd:∀ x∈Set.Icc a b,HasDerivAt f (f' x) x) (h:∀ x∈Set.Ioo a b,f' x<0):StrictAntiOn f (Set.Icc a b):= strictAntiOn_of_deriv_neg (convex_Icc a b) (λ x hx=>(hd x hx).continuousAt.continuousWithinAt) (λ x hx=>by rw[interior_Icc] at hx;rw[(hd x ⟨hx.1.le,hx.2.le⟩).deriv];exact h x hx)
lemma q6 (f:ℕ->ℝ) {a b c:ℕ} (h1:a<=b) (h2:b<=c) : ∑ k∈Icc a c,f k=(∑ k∈Icc a b,f k)+∑ k∈Icc (b+1) c,f k:=by
  rw[<- sum_union (by simp[disjoint_left];omega)];congr 1;ext k;simp only[mem_union,mem_Icc];omega
lemma q7 {u:ℝ} (h1:0<=u) (h2:u<=1/2) : 2*u<=log ((1+u)/(1 - u))/\log ((1+u)/(1 - u))<=2*u+2*u^3/(3*(1 - u^2)):=by
 have h4:∀ t∈Set.Icc (0:ℝ) (1/2),HasDerivAt (λ s=>log ((1+s)/(1 - s))) (2/(1 - t^2)) t:=λ t ht=>by
  have h3:0<1 - t:=by linarith[ht.2]
  have h5:0<1+t:=by linarith[ht.1]
  have:1 - t^2≠0:=by nlinarith[ht.1,ht.2]
  have hq:HasDerivAt (λ s=>(1+s)/(1 - s)) (2/(1 - t)^2) t:=by convert ((hasDerivAt_id' t).const_add 1).div ((hasDerivAt_id' t).const_sub 1) h3.ne' using 1;field_simp;ring
  convert hq.log (div_pos h5 h3).ne' using 1;field_simp;ring
 constructor
 . have h7:∀ t∈Set.Icc (0:ℝ) (1/2),HasDerivAt (λ s=>log ((1+s)/(1 - s)) - 2*s) (2*t^2/(1 - t^2)) t:=λ t ht=>by
    have:1 - t^2≠0:=by nlinarith[ht.1,ht.2]
    convert (h4 t ht).sub ((hasDerivAt_id' t).const_mul 2) using 1;field_simp;ring
   have h0:=q4 h7 (λ t ht=>div_nonneg (by positivity) (by nlinarith[ht.1,ht.2])) ⟨le_rfl,(by norm_num)⟩ ⟨h1,h2⟩ h1;simp only [add_zero,sub_zero,div_one,log_one,mul_zero] at h0;linarith
 . have h6:∀ t∈Set.Icc (0:ℝ) (1/2),HasDerivAt (λ s=>2*s+2*s^3/(3*(1 - s^2)) - log ((1+s)/(1 - s))) (4*t^4/(3*(1 - t^2)^2)) t:=λ t ht=>by
    have:1 - t^2≠0:=by nlinarith[ht.1,ht.2]
    have hn:HasDerivAt (λ s=>2*s^3) (6*t^2) t:=by convert (hasDerivAt_pow 3 t).const_mul 2 using 1;ring
    have hd:HasDerivAt (λ s=>3*(1 - s^2)) (-6*t) t:=by convert ((hasDerivAt_pow 2 t).const_sub 1).const_mul 3 using 1;ring
    convert (((hasDerivAt_id' t).const_mul 2).add (hn.div hd (by nlinarith[ht.1,ht.2]))).sub (h4 t ht) using 1;field_simp;ring
   have h0:=q4 h6 (λ t ht=>by positivity) ⟨le_rfl,(by norm_num)⟩ ⟨h1,h2⟩ h1
   simp only [mul_zero,zero_pow (by norm_num:3≠0),zero_div,add_zero,sub_zero,div_one,log_one] at h0;linarith
lemma q8 {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b:E):‖a - b‖^2=‖a‖^2 - 2*⟪a,b⟫+‖b‖^2:=by
 rw[<- real_inner_self_eq_norm_sq (a - b),inner_sub_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm b a];ring
lemma q9 {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b:E):‖a+b‖^2=‖a‖^2+2*⟪a,b⟫+‖b‖^2:=by
 rw[<- real_inner_self_eq_norm_sq (a+b),inner_add_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm b a];ring
lemma qa {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v:E) (η : ℝ):‖u‖^2 - ‖u - η•v‖^2=2*η*⟪v,u⟫ - η^2*‖v‖^2:=by
 rw[q8,real_inner_smul_right,real_inner_comm u v,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs];ring
lemma qb {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {lam:ℝ} (hl:0<lam) (u v:E) : 2*⟪u,v⟫<=lam*‖u‖^2+(1/lam)*‖v‖^2:=by
 have h0:0<=‖(sqrt lam)•u - (1/sqrt lam)•v‖^2:=sq_nonneg _;rw[q8,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,
  real_inner_smul_left,real_inner_smul_right,sq_sqrt hl.le,div_pow,one_pow,sq_sqrt hl.le] at h0
 have h1:sqrt lam*(1/sqrt lam)=1:=by
  have:=(sqrt_pos.mpr hl).ne'
  field_simp
 rw[<- mul_assoc (sqrt lam),h1,one_mul] at h0;linarith
lemma qc (f:ℕ->ℝ) (a n:ℕ) (h:a<=n):∑ k∈Icc a n,(f (k+1) - f k)=f (n+1) - f a:=by
 obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le' h;clear h
 induction j with
 | zero=>simp
 | succ j ih=>rw[show j+1+a=(j+a)+1 by omega,sum_Icc_succ_top (by omega),ih];ring
lemma qd:(8/3:ℝ)<exp 1:=by
 have h:=sum_le_exp_of_nonneg (by norm_num:(0:ℝ)<=1) 5;simp[sum_range_succ,Nat.factorial] at h;linarith
lemma qe {ι κ : Type*} [Fintype κ] (s:Finset ι) (f:ι->ES κ) (i:κ):(∑ x∈s,f x) i=∑ x∈s,f x i:=by
 classical induction s using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih=>rw[sum_insert ha,sum_insert ha,PiLp.add_apply,ih]
def iidProb {Ω : Type*} (p : Ω → ℝ) {n : ℕ} (ω : Fin n → Ω) : ℝ := ∏ i : Fin n, p (ω i)
def iidExpect {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) {n : ℕ} (X : (Fin n → Ω) → ℝ) : ℝ := ∑ ω : Fin n → Ω, iidProb p ω * X ω

lemma qf {b:Type*} {p:b->ℝ} (hp:∀ z,0<=p z) {n:ℕ} (w:Fin n->b):0<=iidProb p w:=prod_nonneg λ i _=>hp (w i)
lemma qg {b:Type*} [Fintype b] {p:b->ℝ} (hs:∑ z:b,p z=1) (n:ℕ):∑ w:Fin n->b,iidProb p w=1:=by
 unfold iidProb;rw[<- Fintype.prod_sum (λ (_:Fin n) (z:b)=>p z)];simp[hs]
lemma qh {b:Type*} [Fintype b] {p:b->ℝ} (hs:∑ z:b,p z=1) (n:ℕ) (c:ℝ):iidExpect p (λ (_:Fin n->b)=>c)=c:=by
 unfold iidExpect;rw[<- sum_mul,qg hs n,one_mul]
lemma qi {b:Type*} [Fintype b] (p:b->ℝ) {n:ℕ} (X Y:(Fin n->b)->ℝ):iidExpect p (λ w=>X w+Y w)=iidExpect p X+iidExpect p Y:=by
 unfold iidExpect;rw[<- sum_add_distrib];exact sum_congr rfl λ _ _=>by ring
lemma qk {b:Type*} [Fintype b] (p:b->ℝ) {n:ℕ} (X Y:(Fin n->b)->ℝ):iidExpect p (λ w=>X w - Y w)=iidExpect p X - iidExpect p Y:=by
 unfold iidExpect;rw[<- sum_sub_distrib];exact sum_congr rfl λ _ _=>by ring
lemma ql {b:Type*} [Fintype b] (p:b->ℝ) {n:ℕ} (c:ℝ) (X:(Fin n->b)->ℝ):iidExpect p (λ w=>c*X w)=c*iidExpect p X:=by
 unfold iidExpect;rw[mul_sum];exact sum_congr rfl λ _ _=>by ring
lemma qm {b:Type*} [Fintype b] {p:b->ℝ} (hp:∀ z,0<=p z) {n:ℕ} {X Y:(Fin n->b)->ℝ} (h:∀ w,X w<=Y w):iidExpect p X<=iidExpect p Y:= sum_le_sum λ w _=>ml (h w) (qf hp w)
lemma qn {b:Type*} [Fintype b] {p:b->ℝ} (hp:∀ z,0<=p z) {n:ℕ} {X:(Fin n->b)->ℝ} (h:∀ w,0<=X w):0<=iidExpect p X:= sum_nonneg λ w _=>mul_nonneg (qf hp w) (h w)
lemma qo {b:Type*} [Fintype b] (p:b->ℝ) {n m:ℕ} (X:Fin m->(Fin n->b)->ℝ):iidExpect p (λ w=>∑ r:Fin m,X r w)=∑ r:Fin m,iidExpect p (X r):=by
 unfold iidExpect;simp_rw [mul_sum];exact sum_comm
lemma qp {b:Type*} [Fintype b] (p:b->ℝ) {n:ℕ} (X:(Fin (n+1)->b)->ℝ) : iidExpect p X=∑ w:Fin n->b,iidProb p w*(∑ z:b,p z*X (Fin.snoc (α:=λ _=>b) w z)):=by
 unfold iidExpect iidProb;let e:(Fin n->b) × b ≃ (Fin (n+1)->b):=
  ⟨λ q=>Fin.snoc (α:=λ _=>b) q.1 q.2,λ w=>(Fin.init w,w (Fin.last n)),
   λ ⟨w,z⟩=>Prod.ext (by ext i;simp[Fin.init,Fin.snoc]) (by simp[Fin.snoc]),Fin.snoc_init_self⟩
 rw[<- Fintype.sum_equiv e (λ q=>(∏ i,p (e q i))*X (e q)) (λ w=>(∏ i,p (w i))*X w) (λ _=>rfl),Fintype.sum_prod_type];refine sum_congr rfl λ w _=>?_;rw[mul_sum];refine sum_congr rfl λ z _=>?_;have hp:∏ i:Fin (n+1),p (Fin.snoc (α:=λ _=>b) w z i)=(∏ i,p (w i))*p z:=by rw[Fin.prod_univ_castSucc];simp[Fin.snoc]
 change (∏ i:Fin (n+1),p (Fin.snoc (α:=λ _=>b) w z i))*X (Fin.snoc (α:=λ _=>b) w z)=_;rw[hp];ring
lemma qq {b:Type*} [Fintype b] (p:b->ℝ) {n:ℕ} (X:(Fin (n+1)->b)->ℝ) (Y:(Fin n->b)->ℝ) (h:∀ w:Fin n->b,∑ z:b,p z*X (Fin.snoc (α:=λ _=>b) w z)=Y w):iidExpect p X=iidExpect p Y:=by
 rw[qp];unfold iidExpect;exact sum_congr rfl λ w _=>by rw[h w]
lemma qr {b:Type*} [Fintype b] {p:b->ℝ} (hs:∑ z:b,p z=1) {n:ℕ} (X:(Fin n->b)->ℝ) : iidExpect p (λ w:Fin (n+1)->b=>X (Fin.init w))=iidExpect p X:=by
 rw[qp];unfold iidExpect;refine sum_congr rfl λ w _=>?_;have hi:∀ z:b,Fin.init (Fin.snoc (α:=λ _=>b) w z)=w:=λ z=>by ext i;simp[Fin.init,Fin.snoc]
 simp_rw [hi,<- sum_mul,hs,one_mul]
lemma qs {b:Type*} [Fintype b] {p:b->ℝ} (hs:∑ z:b,p z=1) {n:ℕ} (r:Fin (n+1)) (X:(Fin n->b)->ℝ) : iidExpect p (λ w:Fin (n+1)->b=>X (r.removeNth w))=iidExpect p X:=by
 unfold iidExpect iidProb;let e:(Fin n->b) × b ≃ (Fin (n+1)->b):=
  ⟨λ q=>r.insertNth (α:=λ _=>b) q.2 q.1,λ w=>(r.removeNth w,w r),
   λ ⟨w,z⟩=>Prod.ext (by ext i;simp[Fin.removeNth_insertNth]) (by simp[Fin.insertNth_apply_same]),Fin.insertNth_self_removeNth r⟩
 rw[<- Fintype.sum_equiv e (λ q=>(∏ i,p (e q i))*X (r.removeNth (e q))) (λ w=>(∏ i,p (w i))*X (r.removeNth w)) (λ _=>rfl),Fintype.sum_prod_type];refine sum_congr rfl λ w _=>?_;have ht:∀ z:b,(∏ i:Fin (n+1),p (r.insertNth (α:=λ _=>b) z w i))*X (r.removeNth (r.insertNth (α:=λ _=>b) z w))=p z*((∏ i,p (w i))*X w):=λ z=>by
  rw[Fin.removeNth_insertNth,Fin.prod_univ_succAbove _ r];simp only[Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove];ring
 change ∑ z:b,(∏ i,p (r.insertNth (α:=λ _=>b) z w i))*X (r.removeNth (r.insertNth (α:=λ _=>b) z w))=_;simp_rw [ht,<- sum_mul,hs,one_mul]
lemma qt {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (H:E →ₗ[ℝ] E) (β : ℝ) (h0:∀ u v,⟪H u,v⟫=⟪u,H v⟫) (h3:∀ u,0<=⟪H u,u⟫) (h7:∀ u,⟪H u,u⟫<=β*‖u‖^2) (x:E) : ‖H x‖^2<=β*⟪H x,x⟫:=by
 let S:E->E:=λ u=>H u - (β/2)•u;have h9:∀ u,|⟪S u,u⟫|<=(β/2)*‖u‖^2:=λ u=>by
  rw[show ⟪S u,u⟫=⟪H u,u⟫ - (β/2)*‖u‖^2 by simp only[S,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq],abs_le];constructor<;>linarith[h3 u,h7 u]
 have h5:∀ u v,4*⟪S u,v⟫<=β*(‖u‖^2+‖v‖^2):=λ u v=>by
  have h1:S (u+v)=S u+S v:=by simp only[S,map_add,smul_add];abel
  have h2:S (u - v)=S u - S v:=by simp only[S,map_sub,smul_sub];abel
  have h8:⟪S v,u⟫=⟪S u,v⟫:=by simp only[S,inner_sub_left,real_inner_smul_left,h0 v u,real_inner_comm v u,real_inner_comm v (H u)]
  have ha:⟪S (u+v),u+v⟫=⟪S u,u⟫+2*⟪S u,v⟫+⟪S v,v⟫:=by rw[h1,inner_add_left,inner_add_right,inner_add_right,h8];ring
  have hb:⟪S (u - v),u - v⟫=⟪S u,u⟫ - 2*⟪S u,v⟫+⟪S v,v⟫:=by rw[h2,inner_sub_left,inner_sub_right,inner_sub_right,h8];ring
  have h6:‖u+v‖^2+‖u - v‖^2=2*(‖u‖^2+‖v‖^2):=by rw[q9,q8];ring
  have hi:=(abs_le.mp (h9 (u+v))).2;have hh:=(abs_le.mp (h9 (u - v))).1
  calc 4*⟪S u,v⟫=⟪S (u+v),u+v⟫ - ⟪S (u - v),u - v⟫:=(by linarith)
    _<=(β/2)*(‖u+v‖^2+‖u - v‖^2):=(by linarith)
    _=β*(‖u‖^2+‖v‖^2):=by rw[h6];ring
 have he:‖S x‖<=(β/2)*‖x‖:=by
  by_cases hx:‖x‖=0
  . simp[S,norm_eq_zero.mp hx]
  . by_cases hc:‖S x‖=0
    . have:=nonneg_of_mul_nonneg_left ((h3 x).trans (h7 x)) (sq_pos_of_ne_zero hx);rw[hc];positivity
    . have hp:=h5 (‖S x‖•x) (‖x‖•S x)
      have hf:S (‖S x‖•x)=‖S x‖•S x:=by change H (‖S x‖•x) - (β/2)•(‖S x‖•x)=_;rw[map_smul,smul_sub,smul_comm]
      rw[hf,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),Real.norm_of_nonneg (norm_nonneg _)] at hp;have h4:0<2*‖S x‖^2*‖x‖:=by have:=lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx);have:=lt_of_le_of_ne (norm_nonneg (S x)) (Ne.symm hc);positivity
      linarith[le_of_mul_le_mul_left (by linarith:(2*‖S x‖^2*‖x‖)*(2*‖S x‖)<=(2*‖S x‖^2*‖x‖)*(β*‖x‖)) h4]
 have hg:=sq_le_sq' (by linarith[norm_nonneg (S x)]) he;have hd:‖S x‖^2=‖H x‖^2 - β*⟪H x,x⟫+((β/2)*‖x‖)^2:=by
  dsimp[S];rw[q8,real_inner_smul_right,real_inner_comm x (H x),norm_smul,Real.norm_eq_abs,mul_pow,sq_abs];ring
 linarith
lemma qu {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f:E->ℝ} {g:E->E} {β : ℝ} (hg:∀ x,HasFDerivAt f (innerSL ℝ (g x)) x) (h0:∀ x y,‖g y - g x‖<=β*‖y - x‖) (x y:E) : f y<=f x+⟪g x,y - x⟫+(β/2)*‖y - x‖^2:=by
 let d:=y - x;let φ : ℝ->ℝ:=λ t=>f (x+t•d) - f x - t*⟪g x,d⟫ - (β/2)*t^2*‖d‖^2;let φ':ℝ->ℝ:=λ t=>⟪g (x+t•d) - g x,d⟫ - β*t*‖d‖^2;have hd:∀ t,HasDerivAt φ (φ' t) t:=λ t=>by
  have hf:HasDerivAt (λ s=>f (x+s•d)) ⟪g (x+t•d),d⟫ t:=by
   simpa [innerSL_apply] using (hg (x+t•d)).comp_hasDerivAt t (by simpa using ((hasDerivAt_id' t).smul_const d).const_add x:HasDerivAt (λ s:ℝ=>x+s•d) d t)
  have hq:HasDerivAt (λ s:ℝ=>(β/2)*s^2*‖d‖^2) (β*t*‖d‖^2) t:=by convert ((hasDerivAt_pow 2 t).const_mul (β/2)).mul_const (‖d‖^2) using 1;ring
  convert ((hf.sub_const (f x)).sub (by simpa using (hasDerivAt_id' t).mul_const ⟪g x,d⟫)).sub hq using 1;simp only[φ',inner_sub_left]
 obtain ⟨c,hc,h5⟩:=exists_hasDerivAt_eq_slope φ φ' zero_lt_one (λ t _=>(hd t).continuousAt.continuousWithinAt) (λ t _=>hd t);have h4:‖g (x+c•d) - g x‖<=β*(c*‖d‖):=by simpa [norm_smul,Real.norm_of_nonneg hc.1.le] using h0 x (x+c•d)
 have h3:φ' c<=0:=by have:=mr h4 (norm_nonneg d);dsimp[φ'];linarith[real_inner_le_norm (g (x+c•d) - g x) d]
 have h2:φ 0=0:=by simp[φ]
 have h1:φ 1=f y - f x - ⟪g x,d⟫ - (β/2)*‖d‖^2:=by simp only[φ,show x+(1:ℝ)•d=y by simp[d],one_mul,one_pow,mul_one]
 linarith
lemma qv {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f:E->ℝ} {g:E->E} {β : ℝ} (h4:0<β) (hg:∀ x,HasFDerivAt f (innerSL ℝ (g x)) x) (h3:∀ x y,‖g y - g x‖<=β*‖y - x‖) {s:E} (h0:∀ y,f s<=f y) (x:E) : ‖g x‖^2<=2*β*(f x - f s):=by
 let y:=x - (1/β)•g x;have hd:=qu hg h3 x y;rw[show y - x=-(1/β)•g x by simp[y],inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (one_div_pos.mpr h4)] at hd;have h1:(1/(2*β))*‖g x‖^2<=f x - f s:=by
  have:-(1/β)*‖g x‖^2+(β/2)*(1/β*‖g x‖)^2=-(1/(2*β))*‖g x‖^2:=(by field_simp; ring)
  linarith[h0 y]
 have h2:=ml h1 (by positivity:0<=2*β);rwa [<- mul_assoc,mul_one_div_cancel (by positivity:2*β≠0),one_mul] at h2
lemma qw {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f:E->ℝ} {g:E->E} {β : ℝ} (h4:0<β) (hg:∀ x,HasFDerivAt f (innerSL ℝ (g x)) x) (h3:∀ x y,‖g y - g x‖<=β*‖y - x‖) (h0:∀ x y,f x+⟪g x,y - x⟫<=f y) {s:E} (h5:g s=0) (x:E) : (f x - f s)+(1/(2*β))*‖g x‖^2<=⟪g x,x - s⟫:=by
 let z:=s+(1/β)•g x;have h1:=h0 x z;have h2:=qu hg h3 s z;rw[h5,inner_zero_left,add_zero,show z - s=(1/β)•g x by simp[z],norm_smul,Real.norm_of_nonneg (one_div_nonneg.mpr h4.le)] at h2;rw[show z - x=(1/β)•g x - (x - s) by simp[z];abel,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq] at h1;have:(1/β)*‖g x‖^2 - (β/2)*(1/β*‖g x‖)^2=(1/(2*β))*‖g x‖^2:=(by field_simp; ring);linarith
noncomputable def kappa (b : ℝ) : ℝ := (b + sqrt (b ^ 2 + 4)) / 2

lemma qx (b:ℝ) (hb:0<=b):0<kappa b:=by unfold kappa;linarith[sqrt_pos.mpr (by positivity:0<b^2+4)]
lemma qy (b:ℝ):kappa b^2 - b*kappa b - 1=0:=by unfold kappa;nlinarith[sq_sqrt (by positivity:0<=b^2+4)]
def theoremA1_spectral_identity_stmt : Prop :=
  ∀ (b μ : ℝ), 0 < b → b < 2 → 0 ≤ μ → μ ≤ b →
    (b / (2 - b)) * μ * (2 - μ) - μ ^ 2 = 2 * μ * (b - μ) / (2 - b) ∧
    0 ≤ (b / (2 - b)) * μ * (2 - μ) - μ ^ 2
theorem theoremA1_spectral_identity : theoremA1_spectral_identity_stmt := by
 intro b μ hb h4 h2 h1;have h3:0<2 - b:=(by linarith);have h0:(b/(2 - b))*μ*(2 - μ) - μ^2=2*μ*(b - μ)/(2 - b):=(by field_simp; ring);exact ⟨h0,by rw[h0];exact div_nonneg (mul_nonneg (by positivity) (by linarith)) h3.le⟩
def theoremA1_one_step_interpolation_stmt : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : E →ₗ[ℝ] E) (β η : ℝ), 0 < β → 0 < η → β * η < 2 →
    (∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫) → (∀ u, 0 ≤ ⟪H u, u⟫) → (∀ u, ⟪H u, u⟫ ≤ β * ‖u‖ ^ 2) →
    ∀ (x xstar : E),
      let x' := x - η • H (x - xstar); let δ := 2 - β * η
      ‖x' - x‖ ^ 2 ≤ (β * η / δ) * (‖x - xstar‖ ^ 2 - ‖x' - xstar‖ ^ 2) ∧
      (η * δ / β) * ‖H (x - xstar)‖ ^ 2 ≤ ‖x - xstar‖ ^ 2 - ‖x' - xstar‖ ^ 2 ∧
      η * δ * ⟪H (x - xstar), x - xstar⟫ ≤ ‖x - xstar‖ ^ 2 - ‖x' - xstar‖ ^ 2
theorem theoremA1_one_step_interpolation : theoremA1_one_step_interpolation_stmt := by
 intro E _ _ H b e ha h7 h5 h2 h4 h8 x s;set d:=2 - b*e;have h9:0<d:=(by linarith);dsimp only;rw[show x - e•H (x - s) - s=(x - s) - e•H (x - s) by abel,show x - e•H (x - s) - x=-(e•H (x - s)) by abel];set u:=x - s;have h0:=qt H b h2 h4 h8 u;have h6:=qa u (H u) e;have h3:e*d*⟪H u,u⟫<=‖u‖^2 - ‖u - e•H u‖^2:=by have:=ml h0 (sq_nonneg e);dsimp[d];linarith
 have h1:(e*d/b)*‖H u‖^2<=‖u‖^2 - ‖u - e•H u‖^2:=by
  have:=ml h0 (by positivity:0<=e*d/b)
  have:(e*d/b)*(b*⟪H u,u⟫)=e*d*⟪H u,u⟫:=(by field_simp)
  linarith
 refine ⟨?_,h1,h3⟩;rw[norm_neg,norm_smul,Real.norm_of_nonneg h7.le,mul_pow]
 have:=ml h1 (by positivity:0<=b*e/d)
 have:(b*e/d)*((e*d/b)*‖H u‖^2)=e^2*‖H u‖^2:=(by field_simp)
 linarith
lemma qz {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (H:E →ₗ[ℝ] E) (β η : ℝ) (h3:0<η) (h5:β*η<2) (h0:∀ u v,⟪H u,v⟫=⟪u,H v⟫) (h1:∀ u,0<=⟪H u,u⟫) (h9:∀ u,⟪H u,u⟫<=β*‖u‖^2) (s u:E) : ‖(s - η•H s)+η•H u‖^2<=‖s‖^2+(‖u‖^2 - ‖u - η•H u‖^2)/(2 - β*η)^2:=by
 set d:=2 - β*η;have h4:0<d:=(by linarith);let M:E →ₗ[ℝ] E:=η•H;have h6:∀ a b,⟪M a,b⟫=⟪a,M b⟫:=λ a b=>by simp[M,real_inner_smul_left,real_inner_smul_right,h0]
 have h7:∀ a,‖M a‖^2<=(2 - d)*⟪M a,a⟫:=λ a=>by
  have:=ml (qt H β h0 h1 h9 a) (sq_nonneg η);rw[show 2 - d=β*η by dsimp[d];ring]
  simp only[M,LinearMap.smul_apply,norm_smul,Real.norm_of_nonneg h3.le,mul_pow,real_inner_smul_left];linarith
 let w:=d•s+(1 - d)•u;have h8:w - u=d•(s - u):=by simp only[w,smul_sub,sub_smul,one_smul];abel
 have hf:0<=((2 - d)*⟪M (w - u),w - u⟫ - ‖M (w - u)‖^2)+((2 - d)*⟪M u,u⟫ - ‖M u‖^2)+d*⟪M w,w⟫:=by
  have:0<=d*⟪M w,w⟫:=mul_nonneg h4.le (by simp only[M,LinearMap.smul_apply,real_inner_smul_left];exact mul_nonneg h3.le (h1 w))
  linarith[h7 (w - u),h7 u]
 have hL:d^2*(‖s‖^2 - ‖(s - η•H s)+η•H u‖^2)+(‖u‖^2 - ‖u - η•H u‖^2)=
     ((2 - d)*⟪M (w - u),w - u⟫ - ‖M (w - u)‖^2)+((2 - d)*⟪M u,u⟫ - ‖M u‖^2)+d*⟪M w,w⟫:=by
  rw[show (s - η•H s)+η•H u=s - M (s - u) by simp only[M,LinearMap.smul_apply,map_sub];abel];change d^2*(‖s‖^2 - ‖s - M (s - u)‖^2)+(‖u‖^2 - ‖u - M u‖^2)=_;have hc:d^2*(‖s‖^2 - ‖s - M (s - u)‖^2)=2*⟪M (w - u),w - (1 - d)•u⟫ - ‖M (w - u)‖^2:=by
   rw[show ‖s‖^2 - ‖s - M (s - u)‖^2=2*⟪M (s - u),s⟫ - ‖M (s - u)‖^2 by rw[q8,real_inner_comm s (M (s - u))];ring,
    h8,map_smul,norm_smul,Real.norm_of_nonneg h4.le,mul_pow,show w - (1 - d)•u=d•s by simp only[w];abel,real_inner_smul_left,real_inner_smul_right];ring
  have hb:‖u‖^2 - ‖u - M u‖^2=2*⟪M u,u⟫ - ‖M u‖^2:=by rw[q8,real_inner_comm u (M u)];ring
  have hd:⟪M (w - u),w - (1 - d)•u⟫=⟪M w,w⟫ - (2 - d)*⟪M w,u⟫+(1 - d)*⟪M u,u⟫:=by
   rw[map_sub,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,h6 u w,real_inner_comm u (M w)];ring
  have h2:⟪M (w - u),w - u⟫=⟪M w,w⟫ - 2*⟪M w,u⟫+⟪M u,u⟫:=by rw[map_sub,inner_sub_left,inner_sub_right,inner_sub_right,h6 u w,real_inner_comm u (M w)];ring
  have he:‖M (w - u)‖^2=‖M w‖^2 - 2*⟪M w,M u⟫+‖M u‖^2:=by rw[map_sub,q8]
  rw[hc,hb,hd,h2,he];ring
 have ha:=div_nonneg (show 0<=d^2*(‖s‖^2 - ‖(s - η•H s)+η•H u‖^2)+(‖u‖^2 - ‖u - η•H u‖^2) by linarith) (sq_nonneg d);have:(d^2*(‖s‖^2 - ‖(s - η•H s)+η•H u‖^2)+(‖u‖^2 - ‖u - η•H u‖^2))/d^2=
     ‖s‖^2+(‖u‖^2 - ‖u - η•H u‖^2)/d^2 - ‖(s - η•H s)+η•H u‖^2:=(by field_simp; ring)
 linarith
def quadTraj {Ω E : Type*} [AddCommGroup E] [Module ℝ E] (H : Ω → E →ₗ[ℝ] E) (η : ℝ) (x₁ xstar : E) : ∀ {n : ℕ}, (Fin n → Ω) → E
  | 0, _ => x₁
  | _ + 1, ω => let prev := quadTraj H η x₁ xstar (Fin.init ω); prev - η • H (ω (Fin.last _)) (prev - xstar)

def quadDeleted {Ω E : Type*} [AddCommGroup E] [Module ℝ E] (H : Ω → E →ₗ[ℝ] E) (η : ℝ) (x₁ xstar : E) {n : ℕ} (ω : Fin (n + 1) → Ω) (r : Fin (n + 1)) : E :=
  quadTraj H η x₁ xstar (r.removeNth ω)

def quadDeletionSum {Ω E : Type*} [AddCommGroup E] [Module ℝ E] (H : Ω → E →ₗ[ℝ] E) (η : ℝ) (x₁ xstar : E) : ∀ {n : ℕ}, (Fin n → Ω) → E
  | 0, _ => 0
  | n + 1, ω => ∑ r : Fin (n + 1), (quadDeleted H η x₁ xstar ω r - quadTraj H η x₁ xstar ω)

lemma qA {b:Type*} {m:ℕ} (w:Fin (m+2)->b) (r:Fin (m+1)):Fin.init (r.castSucc.removeNth w)=r.removeNth (Fin.init w):=by
 ext i;simp only[Fin.init,Fin.removeNth,Fin.succAbove];split_ifs with h1 h2 h2
 . rfl
 . exact absurd (Fin.castSucc_lt_castSucc_iff.mp h1) h2
 . exact absurd (Fin.castSucc_lt_castSucc_iff.mpr h2) h1
 . rfl
lemma qB {b:Type*} {m:ℕ} (w:Fin (m+2)->b) (r:Fin (m+1)):r.castSucc.removeNth w (Fin.last m)=w (Fin.last (m+1)):=by
 simp only[Fin.removeNth,Fin.succAbove];split_ifs with h
 . exfalso;have h1:(r.castSucc:ℕ)<=m:=Nat.lt_succ_iff.mp r.isLt;have h2:(m:ℕ)<(r.castSucc:ℕ):=by simpa using h
   omega
 . rfl
lemma qC {b E:Type*} [AddCommGroup E] [Module ℝ E] (H:b->E →ₗ[ℝ] E) (η : ℝ) (c s:E) {m:ℕ} (w:Fin (m+2)->b) (r:Fin (m+1)) : quadDeleted H η c s w r.castSucc - quadTraj H η c s w= (quadDeleted H η c s (Fin.init w) r - quadTraj H η c s (Fin.init w)) - η•H (w (Fin.last (m+1))) (quadDeleted H η c s (Fin.init w) r - quadTraj H η c s (Fin.init w)):=by
 have h1:quadDeleted H η c s w r.castSucc=quadDeleted H η c s (Fin.init w) r - η•H (w (Fin.last (m+1))) (quadDeleted H η c s (Fin.init w) r - s):=by
  unfold quadDeleted;conv_lhs=>rw[quadTraj];rw[qA,qB]
 have h0:quadTraj H η c s w=quadTraj H η c s (Fin.init w) - η•H (w (Fin.last (m+1))) (quadTraj H η c s (Fin.init w) - s):=rfl;rw[h1,h0,map_sub,map_sub,map_sub,smul_sub,smul_sub,smul_sub];abel
lemma qD {b E:Type*} [AddCommGroup E] [Module ℝ E] (H:b->E →ₗ[ℝ] E) (η : ℝ) (c s:E) {n:ℕ} (w:Fin (n+1)->b) : quadDeletionSum H η c s w= (quadDeletionSum H η c s (Fin.init w) - η•H (w (Fin.last n)) (quadDeletionSum H η c s (Fin.init w)))+ η•H (w (Fin.last n)) (quadTraj H η c s (Fin.init w) - s):=by
 cases n with
 | zero=>
  change ∑ r:Fin 1,(quadDeleted H η c s w r - quadTraj H η c s w)=(0 - η•H (w (Fin.last 0)) 0)+η•H (w (Fin.last 0)) (c - s);rw[Fin.sum_univ_one];simp only[quadDeleted,quadTraj,map_zero,smul_zero,sub_zero,zero_add];rw[show Fin.last 0=(0:Fin 1) from rfl];abel
 | succ m=>
  simp only[quadDeletionSum];rw[Fin.sum_univ_castSucc];have h0:quadDeleted H η c s w (Fin.last (m+1)) - quadTraj H η c s w=η•H (w (Fin.last (m+1))) (quadTraj H η c s (Fin.init w) - s):=by
   have:(Fin.last (m+1)).removeNth w=Fin.init w:=by ext i;simp[Fin.removeNth,Fin.init,Fin.succAbove_last]
   simp only[quadDeleted,this,quadTraj];abel
  rw[h0];simp_rw [qC];rw[sum_sub_distrib,<- smul_sum,<- map_sum]
def theoremA1_eq10_quadratic_stmt : Prop :=
  ∀ {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : Ω → E →ₗ[ℝ] E) (β η : ℝ), 0 < β → 0 < η → β * η < 2 →
    (∀ z u v, ⟪H z u, v⟫ = ⟪u, H z v⟫) → (∀ z u, 0 ≤ ⟪H z u, u⟫) →
    (∀ z u, ⟪H z u, u⟫ ≤ β * ‖u‖ ^ 2) → ∀ (x₁ xstar : E) (t : ℕ) (ω : Fin t → Ω),
      ‖quadDeletionSum H η x₁ xstar ω‖ ^ 2 ≤
        (‖x₁ - xstar‖ ^ 2 - ‖quadTraj H η x₁ xstar ω - xstar‖ ^ 2) / (2 - β * η) ^ 2
theorem theoremA1_eq10_quadratic : theoremA1_eq10_quadratic_stmt := by
 intro c E _ _ H b e _ h4 h0 h1 h2 h5 d s t;induction t with
 | zero=>intro w;simp[quadDeletionSum,quadTraj]
 | succ n ih=>
  intro w;set u:=quadTraj H e d s (Fin.init w) - s;set z:=w (Fin.last n);rw[qD,show quadTraj H e d s w - s=u - e•H z u by simp only[quadTraj,u,z];abel];have h3:=qz (H z) b e h4 h0 (h1 z) (h2 z) (h5 z) (quadDeletionSum H e d s (Fin.init w)) u;have h6:=ih (Fin.init w);have hc:=add_div (‖d - s‖^2 - ‖u‖^2) (‖u‖^2 - ‖u - e•H z u‖^2) ((2 - b*e)^2);rw[show (‖d - s‖^2 - ‖u‖^2)+(‖u‖^2 - ‖u - e•H z u‖^2)=‖d - s‖^2 - ‖u - e•H z u‖^2 by ring] at hc;linarith
lemma qE {b E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (H:b->E →ₗ[ℝ] E) (β η : ℝ) (h8:0<β) (h7:0<η) (h3:β*η<2) (h4:∀ z u v,⟪H z u,v⟫=⟪u,H z v⟫) (h5:∀ z u,0<=⟪H z u,u⟫) (h9:∀ z u,⟪H z u,u⟫<=β*‖u‖^2) (c s:E) : ∀ {n:ℕ} (w:Fin (n+1)->b) (r:Fin (n+1)), ‖quadDeleted H η c s w r - quadTraj H η c s w‖^2<= ‖quadTraj H η c s (λ i:Fin (r.1+1)=>w ⟨i.1,(by omega)⟩) - quadTraj H η c s (λ i:Fin r.1=>w ⟨i.1,(by omega)⟩)‖^2:=by
 have h0:∀ z (u:E),‖u - η•H z u‖^2<=‖u‖^2:=λ z u=>by
  have h:=(theoremA1_one_step_interpolation (H z) β η h8 h7 h3 (h4 z) (h5 z) (h9 z) u 0).2.2;simp only [sub_zero] at h;linarith[mul_nonneg (mul_nonneg h7.le (by linarith:0<=2 - β*η)) (h5 z u)]
 intro n;induction n with
 | zero=>
  intro w r;have hr:r=0:=Fin.eq_zero r;subst hr;have h1:(λ i:Fin 1=>w ⟨i.1,(by omega)⟩)=w:=by ext i;fin_cases i;rfl
  change ‖c - quadTraj H η c s w‖^2<=‖quadTraj H η c s (λ i:Fin 1=>w ⟨i.1,(by omega)⟩) - c‖^2;rw[h1,norm_sub_rev]
 | succ m ih=>
  intro w r;refine Fin.lastCases ?_ (λ j=>by rw[qC];exact (h0 _ _).trans (ih (Fin.init w) j)) r
  have h6:(Fin.last (m+1)).removeNth w=Fin.init w:=by ext i;simp[Fin.removeNth,Fin.init,Fin.succAbove_last]
  have h1:(λ i:Fin (m+2)=>w ⟨i.1,(by omega)⟩)=w:=by ext i;rfl
  have h2:(λ i:Fin (m+1)=>w ⟨i.1,(by omega)⟩)=Fin.init w:=by ext i;rfl
  change ‖quadDeleted H η c s w (Fin.last (m+1)) - quadTraj H η c s w‖^2<=_;dsimp only [Fin.val_last];rw[quadDeleted,h6,h1,h2,norm_sub_rev]
def theoremA1_young_cancellation_stmt : Prop :=
  ∀ (b d₁ d_next : ℝ), 0 < b → b < 2 →
    let δ := 2 - b; let lam := kappa b / δ
    (b / δ) * (d₁ - d_next) + lam * d_next + (1 / (lam * δ ^ 2)) * (d₁ - d_next) = (kappa b / δ) * d₁
theorem theoremA1_young_cancellation : theoremA1_young_cancellation_stmt := by
 intro b d₁ d_next hb h5;set c:=2 - b;have h4:0<c:=(by linarith);have h0:=qx b hb.le;have h3:=qy b;dsimp only;have h1:1/(kappa b/c*c^2)=1/(kappa b*c):=(by field_simp);have h2:b/c+1/(kappa b*c)=kappa b/c:=by field_simp;linarith
 rw[h1];linear_combination (d₁ - d_next)*h2
def theoremA1_quadratic_last_iterate_stmt : Prop :=
  ∀ {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Ω → ℝ) (H : Ω → E →ₗ[ℝ] E) (β η : ℝ),
    (∀ z, 0 ≤ p z) → (∑ z : Ω, p z = 1) → 0 < β → 0 < η → β * η < 2 →
    (∀ z u v, ⟪H z u, v⟫ = ⟪u, H z v⟫) → (∀ z u, 0 ≤ ⟪H z u, u⟫) →
    (∀ z u, ⟪H z u, u⟫ ≤ β * ‖u‖ ^ 2) → ∀ (x₁ xstar : E) (m : ℕ),
      let t : ℕ := m + 1; let δ := 2 - β * η
      let d_t := iidExpect p (fun ω : Fin m → Ω => ‖quadTraj H η x₁ xstar ω - xstar‖ ^ 2)
      let d_next := iidExpect p (fun ω : Fin (m + 1) → Ω => ‖quadTraj H η x₁ xstar ω - xstar‖ ^ 2)
      let sigma_sq := iidExpect p (fun ω : Fin (m + 1) → Ω =>
        ‖H (ω (Fin.last m)) (quadTraj H η x₁ xstar (Fin.init ω) - xstar)‖ ^ 2)
      let risk := iidExpect p (fun ω : Fin (m + 1) → Ω =>
        (1 / 2 : ℝ) * ⟪H (ω (Fin.last m)) (quadTraj H η x₁ xstar (Fin.init ω) - xstar),
          quadTraj H η x₁ xstar (Fin.init ω) - xstar⟫)
      d_t - d_next ≤ (kappa (β * η) / (δ * t)) * ‖x₁ - xstar‖ ^ 2 ∧
      sigma_sq ≤ (β * kappa (β * η) / (η * δ ^ 2 * t)) * ‖x₁ - xstar‖ ^ 2 ∧
      risk ≤ (kappa (β * η) / (2 * η * δ ^ 2 * t)) * ‖x₁ - xstar‖ ^ 2
theorem theoremA1_quadratic_last_iterate : theoremA1_quadratic_last_iterate_stmt := by
 intro c E _ _ _ p H b e hp h9 hd hb h3 h4 h8 he f s m;set d:=2 - b*e;have hl:0<d:=(by linarith);dsimp only;let Q:∀ {n:ℕ},(Fin n->c)->E:=quadTraj H e f s;let D:∀ {n:ℕ},(Fin (n+1)->c)->Fin (n+1)->E:=quadDeleted H e f s;let S:∀ {n:ℕ},(Fin n->c)->E:=quadDeletionSum H e f s;set hi:=iidExpect p (λ w:Fin m->c=>‖Q w - s‖^2);set h0:=iidExpect p (λ w:Fin (m+1)->c=>‖Q w - s‖^2);have h7:∀ {k:ℕ} (w:Fin k->c),∑ r:Fin k,‖Q (λ i:Fin (r.1+1)=>w ⟨i.1,(by omega)⟩) - Q (λ i:Fin r.1=>w ⟨i.1,(by omega)⟩)‖^2<=(b*e/d)*(‖f - s‖^2 - ‖Q w - s‖^2):=by
  intro k;induction k with
  | zero=>intro w;simp[Q,quadTraj]
  | succ k ih=>
   intro w;rw[Fin.sum_univ_castSucc];have ho:=ih (Fin.init w);have h1:(λ i:Fin (k+1)=>w ⟨i.1,(by omega)⟩)=w:=by ext i;rfl
   have h2:(λ i:Fin k=>w ⟨i.1,(by omega)⟩)=Fin.init w:=by ext i;rfl
   have hk:‖Q w - Q (Fin.init w)‖^2<=(b*e/d)*(‖Q (Fin.init w) - s‖^2 - ‖Q w - s‖^2):=
    (theoremA1_one_step_interpolation (H (w (Fin.last k))) b e hd hb h3 (h4 _) (h8 _) (he _) (Q (Fin.init w)) s).1
   change (∑ r:Fin k,‖Q (λ i:Fin (r.1+1)=>Fin.init w ⟨i.1,(by omega)⟩) - Q (λ i:Fin r.1=>Fin.init w ⟨i.1,(by omega)⟩)‖^2)+_<=_;dsimp only [Fin.val_last];rw[h1,h2];linarith
 set hj:=kappa (b*e)/d;have hg:0<hj:=div_pos (qx (b*e) (by positivity)) hl;have hf:∀ w:Fin (m+1)->c,∑ r:Fin (m+1),(‖D w r - s‖^2 - ‖Q w - s‖^2)<=(kappa (b*e)/d)*‖f - s‖^2:=λ w=>by
  have h1:∑ r:Fin (m+1),(‖D w r - s‖^2 - ‖Q w - s‖^2)=∑ r:Fin (m+1),‖D w r - Q w‖^2+2*⟪Q w - s,S w⟫:=by
   have hm:∀ r:Fin (m+1),‖D w r - s‖^2 - ‖Q w - s‖^2=‖D w r - Q w‖^2+2*⟪Q w - s,D w r - Q w⟫:=λ r=>by
    rw[show D w r - s=(Q w - s)+(D w r - Q w) by abel,q9];ring
   simp_rw [hm,sum_add_distrib,<- mul_sum,<- inner_sum];rfl
  have h2:=(sum_le_sum λ r _=>qE H b e hd hb h3 h4 h8 he f s w r).trans (h7 w);have hy:=qb hg (Q w - s) (S w);have hq:=ml (theoremA1_eq10_quadratic H b e hd hb h3 h4 h8 he f s (m+1) w) (one_div_nonneg.mpr hg.le);have hn:(1/hj)*((‖f - s‖^2 - ‖Q w - s‖^2)/d^2)=(1/(hj*d^2))*(‖f - s‖^2 - ‖Q w - s‖^2):=(by field_simp);have hc:=theoremA1_young_cancellation (b*e) (‖f - s‖^2) (‖Q w - s‖^2) (by positivity) h3;linarith
 have ha:iidExpect p (λ w:Fin (m+1)->c=>∑ r:Fin (m+1),(‖D w r - s‖^2 - ‖Q w - s‖^2))=((m+1:ℕ):ℝ)*(hi - h0):=by
  rw[qo];have ht:∀ r:Fin (m+1),iidExpect p (λ w:Fin (m+1)->c=>‖D w r - s‖^2 - ‖Q w - s‖^2)=hi - h0:=λ r=>by
   rw[qk];congr 1;exact qs h9 r (λ w:Fin m->c=>‖Q w - s‖^2)
  simp_rw [ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 have hh:((m+1:ℕ):ℝ)*(hi - h0)<=(kappa (b*e)/d)*‖f - s‖^2:=by rw[<- ha];exact (qm hp hf).trans_eq (qh h9 (m+1) _)
 have h5:hi - h0<=(kappa (b*e)/(d*((m+1:ℕ):ℝ)))*‖f - s‖^2:=by
  have h:=(le_div_iff₀' (by positivity:(0:ℝ)<((m+1:ℕ):ℝ))).mpr hh;rwa [show (kappa (b*e)/d)*‖f - s‖^2/((m+1:ℕ):ℝ)=(kappa (b*e)/(d*((m+1:ℕ):ℝ)))*‖f - s‖^2 by field_simp] at h
 have h6:hi - h0=iidExpect p (λ w:Fin (m+1)->c=>‖Q (Fin.init w) - s‖^2 - ‖Q w - s‖^2):=by
  rw[qk];congr 1;exact (qr h9 (λ w:Fin m->c=>‖Q w - s‖^2)).symm
 refine ⟨h5,?_,?_⟩
 . have h1:iidExpect p (λ w:Fin (m+1)->c=>(e*d/b)*‖H (w (Fin.last m)) (Q (Fin.init w) - s)‖^2)<=
       iidExpect p (λ w:Fin (m+1)->c=>‖Q (Fin.init w) - s‖^2 - ‖Q w - s‖^2):=
    qm hp λ w=>(theoremA1_one_step_interpolation (H (w (Fin.last m))) b e hd hb h3 (h4 _) (h8 _) (he _) (Q (Fin.init w)) s).2.1
   rw[ql,<- h6] at h1;have h2:=ml (h1.trans h5) (by positivity:0<=b/(e*d));rwa [<- mul_assoc,show b/(e*d)*(e*d/b)=1 by field_simp,one_mul,show b/(e*d)*(kappa (b*e)/(d*((m+1:ℕ):ℝ))*‖f - s‖^2)=b*kappa (b*e)/(e*d^2*((m+1:ℕ):ℝ))*‖f - s‖^2 by field_simp] at h2
 . have h1:iidExpect p (λ w:Fin (m+1)->c=>(2*e*d)*((1/2:ℝ)*⟪H (w (Fin.last m)) (Q (Fin.init w) - s),Q (Fin.init w) - s⟫))<=
       iidExpect p (λ w:Fin (m+1)->c=>‖Q (Fin.init w) - s‖^2 - ‖Q w - s‖^2):=
    qm hp λ w=>by have h:e*d*⟪H (w (Fin.last m)) (Q (Fin.init w) - s),Q (Fin.init w) - s⟫<=‖Q (Fin.init w) - s‖^2 - ‖Q w - s‖^2:=(theoremA1_one_step_interpolation (H (w (Fin.last m))) b e hd hb h3 (h4 _) (h8 _) (he _) (Q (Fin.init w)) s).2.2;linarith
   rw[ql,<- h6] at h1;have h2:=ml (h1.trans h5) (by positivity:0<=1/(2*e*d));rwa [<- mul_assoc,one_div_mul_cancel (by positivity),one_mul,show 1/(2*e*d)*(kappa (b*e)/(d*((m+1:ℕ):ℝ))*‖f - s‖^2)=kappa (b*e)/(2*e*d^2*((m+1:ℕ):ℝ))*‖f - s‖^2 by field_simp] at h2
def corollaryA1_greedy_golden_ratio_stmt : Prop :=
  ∀ (β : ℝ) (T k : ℕ), 0 < β → 1 ≤ T → 1 ≤ k →
    let η := 1 / β; let δ := 2 - β * η
    kappa (β * η) / (2 * η * δ ^ 2 * T) = ((1 + sqrt 5) / 4) * (β / T) ∧
    2 * (kappa (β * η) / (2 * η * δ ^ 2 * T) / β) = (1 + sqrt 5) / (2 * T) ∧
    2 * (kappa (β * η) / (2 * η * δ ^ 2 * k) / β) + 1 / (k : ℝ) = (3 + sqrt 5) / (2 * k) ∧
    (1 + sqrt 5) / 4 < 9 / 2
theorem corollaryA1_greedy_golden_ratio : corollaryA1_greedy_golden_ratio_stmt := by
 intro b T k h0 hT hk;have h3:(T:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega);have h2:(k:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega);have h1:sqrt 5<3:=by rw[<- sqrt_sq (by norm_num:(0:ℝ)<=3)];exact sqrt_lt_sqrt (by norm_num) (by norm_num)
 dsimp only;rw[mul_one_div_cancel h0.ne',show kappa 1=(1+sqrt 5)/2 by unfold kappa;norm_num];refine ⟨by field_simp;ring,by field_simp;ring,by field_simp;ring,(by linarith)⟩
lemma qF (q:ℝ) (h8:0<=q) (h7:q<=1) (t:ℕ) (ht:1<=t) : q*(1 - q)^(t - 1)<=1/(t:ℝ)/\(2<=t->q*(1 - q)^(t - 1)<=1/(exp 1*((t - 1:ℕ):ℝ))):=by
 have h2:2<=t->q*(1 - q)^(t - 1)<=1/(exp 1*((t - 1:ℕ):ℝ)):=λ h4=>by
  set m:=t - 1;have hm:(0:ℝ)<m:=q0 (by omega);have h0:(1 - q)^m<=exp (-((m:ℝ)*q)):=by have:=pl (by linarith) (by linarith[add_one_le_exp (-q)] : 1 - q<=exp (-q)) m;rw[<- exp_nat_mul] at this;simpa [mul_neg] using this
  have h5:((m:ℝ)*q)*exp (-((m:ℝ)*q))<=exp (-1):=by have:=mr (add_one_le_exp ((m:ℝ)*q - 1)) (exp_pos (-((m:ℝ)*q))).le;rw[<- exp_add,show (m:ℝ)*q - 1+-(m*q)=-1 by ring] at this;linarith
  have h1:(m:ℝ)*(q*(1 - q)^m)<=(exp 1)⁻¹:=by rw[<- exp_neg];exact (show (m:ℝ)*(q*(1 - q)^m)=((m:ℝ)*q)*(1 - q)^m by ring) ▸ (ml h0 (by positivity)).trans h5
  rw[le_div_iff₀ (by positivity)];have h3:=ml h1 (exp_pos 1).le;rw[mul_inv_cancel₀ (exp_pos 1).ne'] at h3;linarith
 refine ⟨?_,h2⟩;rcases eq_or_lt_of_le ht with rfl | h4
 . simp[h7]
 . have h6:(t:ℝ)<=exp 1*((t - 1:ℕ):ℝ):=by
    have:(t:ℝ)=((t - 1:ℕ):ℝ)+1:=by exact_mod_cast (show t=t - 1+1 by omega)
    have:(1:ℝ)<=((t - 1:ℕ):ℝ):=by exact_mod_cast (show 1<=t - 1 by omega)
    nlinarith[qd]
   exact (h2 h4).trans (one_div_le_one_div_of_le (by positivity) h6)
def theoremA2_scalar_upper_stmt : Prop :=
  ∀ (β η lam : ℝ) (t : ℕ), 0 < β → 0 < η → β * η < 2 → 0 ≤ lam → lam ≤ β → 1 ≤ t →
    let δ := 2 - β * η
    (1 / 2 : ℝ) * lam * (1 - η * lam) ^ (2 * (t - 1)) ≤ 1 / (2 * η * δ * t) ∧
    (2 ≤ t → (1 / 2 : ℝ) * lam * (1 - η * lam) ^ (2 * (t - 1)) ≤ 1 / (2 * exp 1 * η * δ * ((t - 1 : ℕ) : ℝ)))
theorem theoremA2_scalar_upper : theoremA2_scalar_upper_stmt := by
 intro b e lam t hb h9 h2 h3 h1 ht;set d:=2 - b*e;have ha:0<d:=(by linarith);set q:=2*e*lam - e^2*lam^2;have h8:1 - q=(1 - e*lam)^2:=by dsimp[q];ring
 have h5:0<=q:=by rw[show q=(e*lam)*(2 - e*lam) by dsimp[q];ring];exact mul_nonneg (by positivity) (by nlinarith)
 have h4:e*d*lam<=q:=by
  have:q - e*d*lam=e^2*lam*(b - lam):=by dsimp[q,d];ring
  linarith[mul_nonneg (by positivity:0<=e^2*lam) (by linarith:0<=b - lam)]
 have h0:(1/2:ℝ)*lam*(1 - e*lam)^(2*(t - 1))<=(1/(2*e*d))*(q*(1 - q)^(t - 1)):=by
  rw[pow_mul,<- h8,show (1/2:ℝ)*lam=(1/(2*e*d))*(e*d*lam) by field_simp,mul_assoc];exact ml (mr h4 (pow_nonneg (by linarith[sq_nonneg (1 - e*lam)]) _)) (by positivity)
 obtain ⟨h7,h6⟩:=qF q h5 (by linarith[sq_nonneg (1 - e*lam)]) t ht;exact ⟨(h0.trans (ml h7 (by positivity))).trans_eq (by field_simp),λ ht2=>(h0.trans (ml (h6 ht2) (by positivity))).trans_eq (by field_simp)⟩
def theoremA2_commuting_upper_stmt : Prop :=
  ∀ {Ω : Type*} [Fintype Ω] (d : ℕ) (p : Ω → ℝ) (lam : Ω → Fin d → ℝ) (w₁ : Fin d → ℝ)
    (β η : ℝ) (t : ℕ), (∀ z, 0 ≤ p z) → (∑ z : Ω, p z = 1) →
    0 < β → 0 < η → β * η < 2 → (∀ z j, 0 ≤ lam z j) → (∀ z j, lam z j ≤ β) → 1 ≤ t →
    let δ := 2 - β * η
    let risk := (1 / 2 : ℝ) * ∑ j : Fin d, (∑ z : Ω, p z * lam z j) *
        (∑ z : Ω, p z * (1 - η * lam z j) ^ 2) ^ (t - 1) * w₁ j ^ 2
    risk ≤ (∑ j : Fin d, w₁ j ^ 2) / (2 * η * δ * t) ∧
    (2 ≤ t → risk ≤ (∑ j : Fin d, w₁ j ^ 2) / (2 * exp 1 * η * δ * ((t - 1 : ℕ) : ℝ)))
theorem theoremA2_commuting_upper : theoremA2_commuting_upper_stmt := by
 intro f _ d p lam w₁ b e t hp h5 hc ha h7 h4 h2 ht;set c:=2 - b*e;have hb:0<c:=(by linarith);have h3:∀ C:ℝ,(∀ q,0<=q->q<=1->q*(1 - q)^(t - 1)<=C)->
     (1/2:ℝ)*∑ j:Fin d,(∑ z:f,p z*lam z j)*(∑ z:f,p z*(1 - e*lam z j)^2)^(t - 1)*w₁ j^2<=(∑ j:Fin d,w₁ j^2)*(C/(2*e*c)):=λ C hC=>by
  rw[sum_mul,mul_sum];refine sum_le_sum λ j _=>?_;set qj:=∑ z:f,p z*(2*e*lam z j - e^2*lam z j^2);have h8:1 - qj=∑ z:f,p z*(1 - e*lam z j)^2:=by
   calc 1 - qj=(∑ z:f,p z) - qj:=by rw[h5]
     _=∑ z:f,(p z - p z*(2*e*lam z j - e^2*lam z j^2)):=by rw[<- sum_sub_distrib]
     _=_:=sum_congr rfl λ z _=>by ring
  have h9:0<=qj:=sum_nonneg λ z _=>mul_nonneg (hp z) (by have:=h4 z j;have:=h2 z j;rw[show 2*e*lam z j - e^2*lam z j^2=(e*lam z j)*(2 - e*lam z j) by ring];exact mul_nonneg (by positivity) (by nlinarith));have h6:0<=1 - qj:=by rw[h8];exact sum_nonneg λ z _=>mul_nonneg (hp z) (sq_nonneg _)
  have hd:e*c*(∑ z:f,p z*lam z j)<=qj:=by
   rw[mul_sum];refine sum_le_sum λ z _=>?_;have:=h4 z j;have:=h2 z j;have:(2*e*lam z j - e^2*lam z j^2) - e*c*lam z j=e^2*lam z j*(b - lam z j):=by dsimp[c];ring
   linarith[ml (show e*c*lam z j<=2*e*lam z j - e^2*lam z j^2 by linarith[mul_nonneg (by positivity:0<=e^2*lam z j) (by linarith:0<=b - lam z j)]) (hp z)]
  rw[<- h8];have h1:(∑ z:f,p z*lam z j)<=qj/(e*c):=by rw[le_div_iff₀ (by positivity)];linarith
  calc _<=(1/2:ℝ)*((qj/(e*c))*(1 - qj)^(t - 1)*w₁ j^2):=ml (mr (mr h1 (pow_nonneg h6 _)) (sq_nonneg _)) (by norm_num)
    _=(w₁ j^2/(2*e*c))*(qj*(1 - qj)^(t - 1)):=(by ring_nf)
    _<=(w₁ j^2/(2*e*c))*C:=ml (hC qj h9 (by linarith)) (by positivity)
    _=w₁ j^2*(C/(2*e*c)):=(by ring)
 exact ⟨(h3 (1/t) λ q h0 h1=>(qF q h0 h1 t ht).1).trans_eq (by field_simp),
  λ ht2=>(h3 (1/(exp 1*((t - 1:ℕ):ℝ))) λ q h0 h1=>(qF q h0 h1 t ht).2 ht2).trans_eq (by field_simp)⟩
lemma qG {d:ℝ} (h0:0<d) (hb:d<=1/2):0<1+log (1 - d/2)+log (1+2*d)+(1/d)*log (1 - d):=by
 set P:=(1 - d/2)*(1+2*d);have hl:1<P:=by dsimp[P];nlinarith
 have hm:0<1 - d:=(by linarith);have hg:0<2 - d:=(by linarith);have hD:0<4+3*d - 2*d^2:=(by nlinarith);set u₁:=(P - 1)/(P+1);set u₂:=d/(2 - d);have h7:0<=u₁:=div_nonneg (by linarith) (by linarith);have h6:u₁<=1/2:=by rw[div_le_iff₀ (by linarith)];dsimp[P];nlinarith
 have h8:(1+u₁)/(1 - u₁)=P:=by rw[div_eq_iff (by linarith:1 - u₁≠0)];dsimp[u₁];field_simp;ring
 have he:(6*d - 4*d^2)/(4+3*d - 2*d^2)<=log (1 - d/2)+log (1+2*d):=by
  rw[<- log_mul (by linarith) (by linarith),show (1 - d/2)*(1+2*d)=P from rfl,<- h8];have h1:=(q7 h7 h6).1;have:2*u₁=(6*d - 4*d^2)/(4+3*d - 2*d^2):=by
   dsimp[u₁,P];rw[mul_div_assoc',div_eq_div_iff (by nlinarith) hD.ne'];ring
  linarith
 have h5:0<=u₂:=(by positivity);have h4:u₂<=1/2:=by rw[div_le_iff₀ hg];linarith
 have ha:(1+u₂)/(1 - u₂)=(1 - d)⁻¹:=by rw[div_eq_iff (by linarith:1 - u₂≠0)];dsimp[u₂];field_simp;ring
 have hf:-(2/(2 - d)) - d^2/(6*(1 - d)*(2 - d))<=(1/d)*log (1 - d):=by
  have h2:=(q7 h5 h4).2;rw[ha,log_inv] at h2;have hc:1 - u₂^2=4*(1 - d)/(2 - d)^2:=by dsimp[u₂];field_simp;ring
  have hh:2*u₂+2*u₂^3/(3*(1 - u₂^2))=d*(2/(2 - d)+d^2/(6*(1 - d)*(2 - d))):=by rw[hc];dsimp[u₂];field_simp;ring
  have hj:=ml (show -(d*(2/(2 - d)+d^2/(6*(1 - d)*(2 - d))))<=log (1 - d) by linarith) (one_div_nonneg.mpr h0.le);have:(1/d)*-(d*(2/(2 - d)+d^2/(6*(1 - d)*(2 - d))))=-(2/(2 - d)) - d^2/(6*(1 - d)*(2 - d)):=(by field_simp; ring);linarith
 have hi:0<1+(6*d - 4*d^2)/(4+3*d - 2*d^2) - 2/(2 - d) - d^2/(6*(1 - d)*(2 - d)):=by
  set A:=4+3*d - 2*d^2;set B:=6*(1 - d)*(2 - d);set D:=B*A;have hB:0<B:=(by positivity);have h9:0<D:=mul_pos hB hD;have h1:(6*d - 4*d^2)/A*D=(6*d - 4*d^2)*B:=by rw[show D=B*A from rfl,div_mul_eq_mul_div,show (6*d - 4*d^2)*(B*A)=(6*d - 4*d^2)*B*A by ring,mul_div_cancel_right₀ _ hD.ne']
  have h2:2/(2 - d)*D=12*(1 - d)*A:=by rw[show D=6*(1 - d)*A*(2 - d) by dsimp[D,B];ring,div_mul_eq_mul_div,show 2*(6*(1 - d)*A*(2 - d))=12*(1 - d)*A*(2 - d) by ring,mul_div_cancel_right₀ _ hg.ne']
  have h3:d^2/B*D=d^2*A:=by rw[show D=A*B by dsimp[D];ring,div_mul_eq_mul_div,<- mul_assoc,mul_div_cancel_right₀ _ hB.ne']
  have hd:D+(6*d - 4*d^2)*B - 12*(1 - d)*A - d^2*A=d*(1/2+(1 - 2*d)*(95/2 - 59*d+17*d^2)):=by dsimp[D,A,B];ring
  have hk:(1+(6*d - 4*d^2)/A - 2/(2 - d) - d^2/B)*D=d*(1/2+(1 - 2*d)*(95/2 - 59*d+17*d^2)):=by
   have:(1+(6*d - 4*d^2)/A - 2/(2 - d) - d^2/B)*D=D+(6*d - 4*d^2)/A*D - 2/(2 - d)*D - d^2/B*D:=(by ring)
   linarith
  exact pos_of_mul_pos_left (hk ▸ mul_pos h0 (by linarith[mul_nonneg (by linarith:0<=1 - 2*d) (by nlinarith[sq_nonneg d] : 0<=95/2 - 59*d+17*d^2)])) h9.le
 linarith
def theoremA2_1d_matching_lower_stmt : Prop :=
  ∀ (β δ x₁ xstar : ℝ), 0 < β → 0 < δ → δ ≤ 1 → x₁ ≠ xstar →
    let η := (2 - δ) / β; let t := Nat.ceil (1 / (2 * δ))
    (x₁ - xstar) ^ 2 / (2 * exp 1 * η * δ * (t : ℝ)) < (β / 2) * (1 - δ) ^ (2 * (t - 1)) * (x₁ - xstar) ^ 2
theorem theoremA2_1d_matching_lower : theoremA2_1d_matching_lower_stmt := by
 intro b c f g hn hd hm hp;set e:=(2 - c)/b;set t:=Nat.ceil (1/(2*c));have hr:0<e:=div_pos (by linarith) hn;have hj:1<=t:=Nat.one_le_iff_ne_zero.mpr λ h0=>by have:=Nat.le_ceil (1/(2*c));rw[show Nat.ceil (1/(2*c))=0 from h0,Nat.cast_zero] at this;linarith[show 0<1/(2*c) by positivity]
 suffices hR:1<exp 1*(2 - c)*c*(t:ℝ)*(1 - c)^(2*(t - 1)) by
  have hh:1/(2*exp 1*e*c*(t:ℝ))<(b/2)*(1 - c)^(2*(t - 1)):=by
   rw[div_lt_iff₀ (by positivity)];have:(2*exp 1*e*c*(t:ℝ))*((b/2)*(1 - c)^(2*(t - 1)))=exp 1*(2 - c)*c*(t:ℝ)*(1 - c)^(2*(t - 1)):=by dsimp[e];field_simp
   linarith
  have hf:=mul_lt_mul_of_pos_right hh (sq_pos_of_ne_zero (sub_ne_zero.mpr hp));rwa [one_div_mul_eq_div] at hf
 by_cases h3:1/2<c
 . have h4:t=1:=le_antisymm (Nat.ceil_le.mpr (by rw[div_le_iff₀ (by positivity)];push_cast;linarith)) hj
   rw[h4];simp only[Nat.cast_one,tsub_self,mul_zero,pow_zero,mul_one];have:(3/4:ℝ)<=(2 - c)*c:=(by nlinarith);have:(2:ℝ)<exp 1:=by linarith[qd]
   nlinarith
 . push_neg at h3
   have hi:0<1 - c:=(by linarith);have hq:0<2 - c:=(by linarith);have h9:0<1 - c/2:=(by linarith);have he:(0:ℝ)<t:=q0 (by omega);set q:ℝ:=(t:ℝ) - 1/(2*c);have hc:0<=q:=sub_nonneg.mpr (Nat.le_ceil _);have h7:q<1:=by linarith[Nat.ceil_lt_add_one (by positivity:0<=1/(2*c))]
   have h8:0<1+2*c*q:=(by nlinarith);have h4:(t:ℝ)=1/(2*c)+q:=by dsimp[q];ring
   rw[<- log_pos_iff (by positivity:0<=exp 1*(2 - c)*c*(t:ℝ)*(1 - c)^(2*(t - 1)))];have h5:log ((1 - c)^(2*(t - 1)))=(1/c+2*q - 2)*log (1 - c):=by
    rw[log_pow,show ((2*(t - 1):ℕ):ℝ)=2*((t:ℝ) - 1) by have:((t - 1:ℕ):ℝ)+1=t:=(by exact_mod_cast Nat.sub_add_cancel hj);push_cast;linarith,h4];congr 1;field_simp
   have h6:log (exp 1*(2 - c)*c*(t:ℝ)*(1 - c)^(2*(t - 1)))=1+log (1 - c/2)+log (1+2*c*q)+(1/c+2*(q - 1))*log (1 - c):=by
    have ho:exp 1*(2 - c)*c*(t:ℝ)*(1 - c)^(2*(t - 1))=exp 1*(1 - c/2)*(1+2*c*q)*(1 - c)^(2*(t - 1)):=by
     rw[mul_assoc (exp 1*(2 - c)) c (t:ℝ),show c*(t:ℝ)=1/2+c*q by rw[h4];field_simp];ring
    rw[ho,log_mul (by positivity) (by positivity),log_mul (by positivity) h8.ne',log_mul (exp_pos 1).ne' h9.ne',log_exp,h5];ring
   rw[h6];let φ : ℝ->ℝ:=λ u=>log (1+2*c*u)+2*u*log (1 - c);have ha:∀ u∈Set.Icc (0:ℝ) 1,HasDerivAt φ (2*c/(1+2*c*u)+2*log (1 - c)) u:=λ u hu=>
    (by convert (((hasDerivAt_id' u).const_mul (2*c)).const_add 1).log (by nlinarith[hu.1]) using 1;ring:HasDerivAt (λ s:ℝ=>log (1+2*c*s)) (2*c/(1+2*c*u)) u).add
     (by convert ((hasDerivAt_id' u).const_mul 2).mul_const (log (1 - c)) using 1;ring)
   have hb:=q5 ha λ u hu=>by
    have hg:log (1 - c)< -c:=by linarith[log_lt_sub_one_of_pos hi (by linarith:1 - c≠1)]
    have hl:2*c/(1+2*c*u)<=2*c:=by rw[div_le_iff₀ (by nlinarith[hu.1])];linarith[mul_nonneg (mul_nonneg (by norm_num:(0:ℝ)<=4) (sq_nonneg c)) hu.1.le]
    linarith
   have hk:=hb ⟨hc,h7.le⟩ ⟨zero_le_one,le_rfl⟩ h7;dsimp[φ] at hk;simp only [mul_one] at hk;linarith[qG hd h3]
abbrev OK (k:ℕ):=Option (Fin k)
lemma qH {x:ℝ} (h2:0<=x) (h3:x<=1/2):-x - x^2<=log (1 - x):=by
 let f:ℝ->ℝ:=λ t=>log (1 - t)+t+t^2;have hd:∀ t∈Set.Icc (0:ℝ) (1/2),HasDerivAt f (t*(1 - 2*t)/(1 - t)) t:=λ t ht=>by
  have h1:0<1 - t:=by linarith[ht.2]
  have hl:HasDerivAt (λ s=>log (1 - s)) (-(1/(1 - t))) t:=by convert ((hasDerivAt_id' t).const_sub (1:ℝ)).log h1.ne' using 1;field_simp
  convert (hl.add (hasDerivAt_id' t)).add (hasDerivAt_pow 2 t) using 1;field_simp;ring
 have h0:=q4 hd (λ t ht=>div_nonneg (mul_nonneg ht.1.le (by linarith[ht.2])) (by linarith[ht.2])) ⟨le_rfl,(by norm_num)⟩ ⟨h2,h3⟩ h2;simp only [f,sub_zero,log_one,add_zero,zero_pow (by norm_num:2≠0)] at h0;linarith
lemma qI (k:ℕ) (hk:1<=k) : 1<=((k:ℝ)+1/2)*log (((k+1:ℕ):ℝ)/(k:ℝ))/\ ((k:ℝ)+1/2)*log (((k+1:ℕ):ℝ)/(k:ℝ))<=1+1/(12*(k:ℝ)) - 1/(12*((k+1:ℕ):ℝ)):=by
 have h6:(0:ℝ)<k:=q0 (by omega);set u:ℝ:=1/(2*(k:ℝ)+1);have h5:0<u:=(by positivity);have h4:u<=1/2:=by rw[show u=1/(2*(k:ℝ)+1) from rfl,div_le_div_iff₀ (by positivity) (by norm_num)];linarith[show (1:ℝ)<=k by exact_mod_cast hk]
 have h2:1 - u^2=4*(k:ℝ)*((k:ℝ)+1)/(2*(k:ℝ)+1)^2:=by simp only[u];field_simp;ring
 have h1:((k+1:ℕ):ℝ)/(k:ℝ)=(1+u)/(1 - u):=by rw[div_eq_div_iff h6.ne' (by linarith:1 - u≠0)];push_cast;simp only[u];field_simp;ring
 have h0:(k:ℝ)+1/2=1/(2*u):=by simp only[u];field_simp
 have h3:1/(12*(k:ℝ)) - 1/(12*((k+1:ℕ):ℝ))=u^2/(3*(1 - u^2)):=by rw[h2];push_cast;simp only[u];field_simp;ring
 obtain ⟨h7,h8⟩:=q7 h5.le h4;refine ⟨by rw[h1,h0,one_div_mul_eq_div,le_div_iff₀ (by positivity)];linarith,?_⟩;rw[h1,h0,add_sub_assoc,h3,one_div_mul_eq_div,div_le_iff₀ (by positivity)];have:(1+u^2/(3*(1 - u^2)))*(2*u)=2*u+2*u^3/(3*(1 - u^2)):=by
  have:1 - u^2≠0:=(by nlinarith)
  field_simp
 linarith
lemma qJ (n:ℕ) (hn:1<=n) :
    let a:=log (Nat.factorial n:ℝ) - ((n:ℝ)+1/2)*log (n:ℝ)+(n:ℝ);11/12+1/(12*(n:ℝ))<=a/\a<=1:=by
 let A:ℕ->ℝ:=λ m=>log (Nat.factorial m:ℝ) - ((m:ℝ)+1/2)*log (m:ℝ)+(m:ℝ);obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le' hn;clear hn;induction m with
 | zero=>simp only[zero_add,Nat.factorial_one,Nat.cast_one,log_one,mul_zero,sub_zero];norm_num
 | succ j ih=>
  have h3:(0:ℝ)<((j+1:ℕ):ℝ):=(by positivity);have h0:(0:ℝ)<((j+2:ℕ):ℝ):=(by positivity);have h4:(0:ℝ)<(Nat.factorial (j+1):ℝ):=q0 (Nat.factorial_pos _);have h2:A (j+1) - A (j+2)=(((j+1:ℕ):ℝ)+1/2)*log (((j+2:ℕ):ℝ)/((j+1:ℕ):ℝ)) - 1:=by
   dsimp only [A];rw[show j+2=(j+1)+1 from rfl,Nat.factorial_succ (j+1),Nat.cast_mul,log_mul h0.ne' h4.ne',log_div h0.ne' h3.ne'];push_cast;ring_nf
  have h1:=qI (j+1) (by omega);rw[show j+1+1=j+2 from rfl] at h1;dsimp only at ih;change 11/12+1/(12*((j+1:ℕ):ℝ))<=A (j+1)/\A (j+1)<=1 at ih;change 11/12+1/(12*((j+2:ℕ):ℝ))<=A (j+2)/\A (j+2)<=1;constructor<;>linarith[ih.1,ih.2,h1.1,h1.2,h2]
lemma qK {s L:ℕ} {p:ℝ} (hL:1<=L) (he:L<s) (h7:0<p) (hh:p<1) : exp (-(13/12:ℝ) - ((L:ℝ) - (s:ℝ)*p)^2/((s:ℝ)*p*(1 - p)))* sqrt ((s:ℝ)/((L:ℝ)*((s - L:ℕ):ℝ)))<=(Nat.choose s L:ℝ)*p^L*(1 - p)^(s - L):=by
 have h5:=q0 (show 0<s by omega);have h8:=q0 (show 0<L by omega);have h0:=q0 (show 0<s - L by omega);have h3:0<1 - p:=(by linarith);have h4:=q3 he.le;have hd:=q0 (Nat.choose_pos he.le);have hg:=q0 (Nat.factorial_pos s);have hb:=q0 (Nat.factorial_pos L);have h6:=q0 (Nat.factorial_pos (s - L));have ha:(Nat.choose s L:ℝ)=(Nat.factorial s:ℝ)/((Nat.factorial L:ℝ)*(Nat.factorial (s - L):ℝ)):=
  (eq_div_iff (mul_pos hb h6).ne').mpr (by exact_mod_cast (by linarith[Nat.choose_mul_factorial_mul_factorial he.le] : Nat.choose s L*(L.factorial*(s - L).factorial)=s.factorial))
 have h9:log ((Nat.choose s L:ℝ)*p^L*(1 - p)^(s - L))=
     (log (Nat.factorial s:ℝ) - (s+1/2)*log s+s) - (log (Nat.factorial L:ℝ) - (L+1/2)*log L+L) -
     (log (Nat.factorial (s - L):ℝ) - (((s - L:ℕ):ℝ)+1/2)*log (s - L:ℕ)+(s - L:ℕ))+
     (1/2)*log (s/(L*(s - L:ℕ))) - (L*log (L/(s*p))+(s - L:ℕ)*log ((s - L:ℕ)/(s*(1 - p)))):=by
  rw[log_mul (mul_pos hd (pow_pos h7 L)).ne' (pow_pos h3 (s - L)).ne',log_mul hd.ne' (pow_pos h7 L).ne',
   ha,log_div hg.ne' (mul_pos hb h6).ne',log_mul hb.ne' h6.ne',log_pow,log_pow,
   log_div h5.ne' (mul_pos h8 h0).ne',log_mul h8.ne' h0.ne',log_div h8.ne' (mul_pos h5 h7).ne',
   log_mul h5.ne' h7.ne',log_div h0.ne' (mul_pos h5 h3).ne',log_mul h5.ne' h3.ne',h4];ring
 have hf:L*log (L/(s*p))+(s - L:ℕ)*log ((s - L:ℕ)/(s*(1 - p)))<=(L - s*p)^2/(s*p*(1 - p)):=by
  have h1:=ml (log_le_sub_one_of_pos (div_pos h8 (mul_pos h5 h7))) h8.le;have h2:=ml (log_le_sub_one_of_pos (div_pos h0 (mul_pos h5 h3))) h0.le;have:(L:ℝ)*(L/(s*p) - 1)+(s - L:ℕ)*((s - L:ℕ)/(s*(1 - p)) - 1)=(L - s*p)^2/(s*p*(1 - p)):=by rw[h4];field_simp;ring
  linarith
 have hc:=exp_le_exp.mpr (by rw[h9];linarith[(qJ s (by omega)).1,(qJ L hL).2,(qJ (s - L) (by omega)).2,hf,show (0:ℝ)<=1/(12*(s:ℝ)) by positivity] :
   -(13/12:ℝ) - (L - s*p)^2/(s*p*(1 - p))+(1/2)*log (s/(L*(s - L:ℕ)))<=log ((Nat.choose s L:ℝ)*p^L*(1 - p)^(s - L)))
 rwa [exp_log (mul_pos (mul_pos hd (pow_pos h7 L)) (pow_pos h3 (s - L))),exp_add,
  show exp ((1/2)*log (s/(L*(s - L:ℕ))))=sqrt (s/(L*(s - L:ℕ))) by rw[sqrt_eq_rpow,rpow_def_of_pos (by positivity),mul_comm]] at hc
abbrev TreeVertex (k L : ℕ) :=
  { v : Σ j : Fin (L + 1), Fin j.1 → Fin k // ∀ i : Fin (v.1.1 - 1), v.2 ⟨i.1, by omega⟩ ≠ v.2 ⟨i.1 + 1, by omega⟩ }
abbrev TV:=TreeVertex
abbrev EV (k L:ℕ):=ES (TV k L)
def treeRoot {k L : ℕ} : TV k L := ⟨⟨0, Fin.elim0⟩, fun i => Fin.elim0 i⟩
def treeLast? {k L : ℕ} (v : TV k L) : OK k := if h : 0 < v.1.1.1 then some (v.1.2 ⟨v.1.1.1 - 1, by omega⟩) else none

def treeMate {k L : ℕ} (c : Fin k) (v : TV k L) : TV k L :=
  if hpos : 0 < v.1.1.1 then
    if hlast : v.1.2 ⟨v.1.1.1 - 1, by omega⟩ = c then
      ⟨⟨⟨v.1.1.1 - 1, by have := v.1.1.isLt; omega⟩, fun i => v.1.2 ⟨i.1, by have := i.isLt; dsimp at this; omega⟩⟩, fun i => v.2 ⟨i.1, by have := i.isLt; dsimp at this; omega⟩⟩
    else if hlt : v.1.1.1 < L then
      ⟨⟨⟨v.1.1.1 + 1, by omega⟩, fun i => if hi : i.1 < v.1.1.1 then v.1.2 ⟨i.1, hi⟩ else c⟩,
        fun i => by
          dsimp only; have hilt := i.isLt; dsimp at hilt; by_cases h1 : i.1 + 1 < v.1.1.1
          · rw [dif_pos (by omega), dif_pos h1]; exact v.2 ⟨i.1, by omega⟩
          · rw [dif_pos (by omega), dif_neg h1, show (⟨i.1, by omega⟩ : Fin v.1.1.1) = ⟨v.1.1.1 - 1, by omega⟩ by ext; dsimp; omega]; exact hlast⟩
    else v
  else if hlt : v.1.1.1 < L then ⟨⟨⟨1, by omega⟩, fun _ => c⟩, fun i => Fin.elim0 i⟩ else v

lemma qL {k L:ℕ} {u v:TV k L} (hj:u.1.1=v.1.1) (hp:∀ (i:ℕ) (hu:i<u.1.1.1) (hv:i<v.1.1.1),u.1.2 ⟨i,hu⟩=v.1.2 ⟨i,hv⟩):u=v:=by
 rcases u with ⟨⟨ju,pu⟩,_⟩;rcases v with ⟨⟨jv,pv⟩,_⟩;dsimp only at hj hp;subst hj;congr 1;congr 1;funext i;exact hp i.1 i.isLt i.isLt
lemma qM {k L:ℕ} (c:Fin k) (v:TV k L):treeMate c (treeMate c v)=v:=by
 have h5:=v.1.1.isLt;unfold treeMate;by_cases h1:0<v.1.1.1
 . rw[dif_pos h1];by_cases h0:v.1.2 ⟨v.1.1.1 - 1,(by omega)⟩=c
   . rw[dif_pos h0];by_cases h2:0<v.1.1.1 - 1
     . rw[dif_pos h2]
       have h6:v.1.2 ⟨v.1.1.1 - 1 - 1,(by omega)⟩≠c:=by
        have h4:=v.2 ⟨v.1.1.1 - 2,(by omega)⟩;rw[show (⟨v.1.1.1 - 2,(by omega)⟩ : Fin v.1.1.1)=⟨v.1.1.1 - 1 - 1,(by omega)⟩ by ext;dsimp;omega,
         show (⟨v.1.1.1 - 2+1,(by omega)⟩ : Fin v.1.1.1)=⟨v.1.1.1 - 1,(by omega)⟩ by ext;dsimp;omega,h0] at h4;exact h4
       rw[dif_neg h6,dif_pos (by dsimp;omega)];apply qL (by ext;dsimp;omega);intro i hu hv;dsimp only at hu ⊢;by_cases hi:i<v.1.1.1 - 1
       . rw[dif_pos hi]
       . rw[dif_neg hi,show (⟨i,hv⟩ : Fin v.1.1.1)=⟨v.1.1.1 - 1,(by omega)⟩ by ext;dsimp;omega,h0]
     . rw[dif_neg h2,dif_pos (by dsimp;omega)];apply qL (by ext;dsimp;omega)
       intro i hu hv;dsimp only at hu ⊢;rw[show (⟨i,hv⟩ : Fin v.1.1.1)=⟨v.1.1.1 - 1,(by omega)⟩ by ext;dsimp;omega,h0]
   . rw[dif_neg h0];by_cases h3:v.1.1.1<L
     . rw[dif_pos h3,dif_pos (by dsimp;omega),dif_pos (by dsimp;rw[dif_neg (by omega)])];apply qL (by ext;simp);intro i hu hv;dsimp only at hu ⊢;rw[dif_pos hv]
     . rw[dif_neg h3,dif_pos h1,dif_neg h0,dif_neg h3]
 . rw[dif_neg h1];by_cases h3:v.1.1.1<L
   . rw[dif_pos h3,dif_pos (by dsimp;omega),dif_pos rfl];apply qL (by ext;dsimp;omega);intro i hu _;dsimp only at hu;omega
   . rw[dif_neg h3,dif_neg h1,dif_neg h3]
lemma qN {k L:ℕ} (c:Fin k) (v:TV k L):treeMate c v=v↔v.1.1.1=L/\treeLast? v≠some c:=by
 have h3:=v.1.1.isLt;unfold treeMate treeLast?;by_cases h1:0<v.1.1.1
 . rw[dif_pos h1,dif_pos h1];by_cases h0:v.1.2 ⟨v.1.1.1 - 1,(by omega)⟩=c
   . rw[dif_pos h0];simp only[ne_eq,h0,not_true_eq_false,and_false,iff_false];intro h;have:=congrArg (λ w:TV k L=>w.1.1.1) h;dsimp at this;omega
   . rw[dif_neg h0];by_cases h2:v.1.1.1<L
     . rw[dif_pos h2];simp only[ne_eq,Option.some.injEq,h0,not_false_eq_true,and_true];exact ⟨λ h=>by have:=congrArg (λ w:TV k L=>w.1.1.1) h;dsimp at this;omega,λ h=>by omega⟩
     . rw[dif_neg h2];simp only[true_iff,ne_eq,Option.some.injEq];exact ⟨by omega,h0⟩
 . rw[dif_neg h1,dif_neg h1];by_cases h2:v.1.1.1<L
   . rw[dif_pos h2];exact ⟨λ h=>by have:=congrArg (λ w:TV k L=>w.1.1.1) h;dsimp at this;omega,λ ⟨h,_⟩=>by omega⟩
   . rw[dif_neg h2];simp[show v.1.1.1=L by omega]
lemma qO {k L:ℕ} (c:Fin k) (v:TV k L) (h2:v.1.1.1<L) (h1:treeLast? v≠some c) : (treeMate c v).1.1.1=v.1.1.1+1/\treeLast? (treeMate c v)=some c:=by
 unfold treeLast? at h1 ⊢;unfold treeMate;by_cases h0:0<v.1.1.1
 . rw[dif_pos h0] at h1;simp only [ne_eq,Option.some.injEq] at h1;rw[dif_pos h0,dif_neg h1,dif_pos h2]
   exact ⟨rfl,by rw[dif_pos (by dsimp;omega)];dsimp;rw[dif_neg (by omega)]⟩
 . rw[dif_neg h0,dif_pos h2];exact ⟨by dsimp;omega,by rw[dif_pos (by dsimp;omega)]⟩
lemma qP {k L:ℕ} (c:Fin k) (v:TV k L):(treeMate c v).1.1.1<=v.1.1.1+1/\v.1.1.1<=(treeMate c v).1.1.1+1:=by
 have h1:∀ w:TV k L,(treeMate c w).1.1.1<=w.1.1.1+1:=λ w=>by unfold treeMate;split_ifs<;>dsimp<;>omega
 exact ⟨h1 v,by simpa [qM] using h1 (treeMate c v)⟩
noncomputable def treeH {k L : ℕ} (β : ℝ) (c : Fin k) : EV k L →ₗ[ℝ] EV k L where
  toFun x := (WithLp.equiv 2 (TV k L → ℝ)).symm fun v => (β / 2) * (x v - x (treeMate c v))
  map_add' x y := by ext v; change (β / 2) * (x v + y v - (x (treeMate c v) + y (treeMate c v))) = (β / 2) * (x v - x (treeMate c v)) + (β / 2) * (y v - y (treeMate c v)); ring
  map_smul' a x := by ext v; change (β / 2) * (a * x v - a * x (treeMate c v)) = a * ((β / 2) * (x v - x (treeMate c v))); ring

noncomputable def treeHAbs {k L : ℕ} (β : ℝ) (c : Fin k) : EV k L →ₗ[ℝ] EV k L where
  toFun x := (WithLp.equiv 2 (TV k L → ℝ)).symm fun v => if treeMate c v = v then (β / 2) * x v else (β / 2) * (x v - x (treeMate c v))
  map_add' x y := by ext v; change (if treeMate c v = v then (β / 2) * (x v + y v) else (β / 2) * (x v + y v - (x (treeMate c v) + y (treeMate c v)))) = (if treeMate c v = v then (β / 2) * x v else (β / 2) * (x v - x (treeMate c v))) + (if treeMate c v = v then (β / 2) * y v else (β / 2) * (y v - y (treeMate c v))); split_ifs <;> ring
  map_smul' a x := by ext v; change (if treeMate c v = v then (β / 2) * (a * x v) else (β / 2) * (a * x v - a * x (treeMate c v))) = a * (if treeMate c v = v then (β / 2) * x v else (β / 2) * (x v - x (treeMate c v))); split_ifs <;> ring

noncomputable def treeH0 {k L : ℕ} (β : ℝ) : EV k L →ₗ[ℝ] EV k L where
  toFun x := (WithLp.equiv 2 (TV k L → ℝ)).symm fun v => if v.1.1.1 = L then β * x v else 0
  map_add' x y := by ext v; change (if v.1.1.1 = L then β * (x v + y v) else 0) = (if v.1.1.1 = L then β * x v else 0) + (if v.1.1.1 = L then β * y v else 0); split_ifs <;> ring
  map_smul' a x := by ext v; change (if v.1.1.1 = L then β * (a * x v) else 0) = a * (if v.1.1.1 = L then β * x v else 0); split_ifs <;> ring

lemma qQ {k L:ℕ} (β : ℝ) (c:Fin k) (x:EV k L) (v:TV k L):treeH β c x v=(β/2)*(x v - x (treeMate c v)):=rfl
lemma qR {k L:ℕ} (β : ℝ) (c:Fin k) (x:EV k L) (v:TV k L):treeHAbs β c x v=if treeMate c v=v then (β/2)*x v else (β/2)*(x v - x (treeMate c v)):=rfl
lemma qS {k L:ℕ} (β : ℝ) (x:EV k L) (v:TV k L):treeH0 β x v=if v.1.1.1=L then β*x v else 0:=rfl
lemma qT {k L:ℕ} (c:Fin k) (f:TV k L->ℝ):∑ v:TV k L,f (treeMate c v)=∑ v:TV k L,f v:= Equiv.sum_comp ⟨treeMate c,treeMate c,qM c,qM c⟩ f
lemma qU {k L:ℕ} (β : ℝ) (c:Fin k) (x y:EV k L):⟪treeH β c x,y⟫=(β/4)*∑ v:TV k L,(x v - x (treeMate c v))*(y v - y (treeMate c v)):=by
 have h1:⟪treeH β c x,y⟫=(β/2)*∑ v,(x v - x (treeMate c v))*y v:=by
  rw[PiLp.inner_apply,mul_sum];exact sum_congr rfl λ v _=>by rw[RCLike.inner_apply,conj_trivial,qQ];ring
 have h2:∑ v,(x v - x (treeMate c v))*y v=-(∑ v,(x v - x (treeMate c v))*y (treeMate c v)):=by
  rw[<- qT c (λ v=>(x v - x (treeMate c v))*y (treeMate c v)),<- sum_neg_distrib];exact sum_congr rfl λ v _=>by rw[qM];ring
 have h3:∑ v,(x v - x (treeMate c v))*(y v - y (treeMate c v))=(∑ v,(x v - x (treeMate c v))*y v) - ∑ v,(x v - x (treeMate c v))*y (treeMate c v):=by
  rw[<- sum_sub_distrib];exact sum_congr rfl λ v _=>by ring
 rw[h1,h3,h2];ring
def theoremA3_tree_hessians_valid_stmt : Prop :=
  ∀ (k L : ℕ) (β : ℝ), 0 < β →
    (∀ (c : Fin k) (x y : EuclideanSpace ℝ (TreeVertex k L)),
      ⟪treeH β c x, y⟫ = ⟪x, treeH β c y⟫ ∧ 0 ≤ ⟪treeH β c x, x⟫ ∧ ⟪treeH β c x, x⟫ ≤ β * ‖x‖ ^ 2 ∧
      ⟪treeHAbs β c x, y⟫ = ⟪x, treeHAbs β c y⟫ ∧ 0 ≤ ⟪treeHAbs β c x, x⟫ ∧ ⟪treeHAbs β c x, x⟫ ≤ β * ‖x‖ ^ 2) ∧
    (∀ (x y : EuclideanSpace ℝ (TreeVertex k L)),
      ⟪treeH0 β x, y⟫ = ⟪x, treeH0 β y⟫ ∧ 0 ≤ ⟪treeH0 β x, x⟫ ∧ ⟪treeH0 β x, x⟫ ≤ β * ‖x‖ ^ 2)
theorem theoremA3_tree_hessians_valid : theoremA3_tree_hessians_valid_stmt := by
 intro k L b h3;constructor
 . intro c x y
   have h2:∑ v:TV k L,(x v^2+x (treeMate c v)^2)=2*‖x‖^2:=by rw[EuclideanSpace.norm_sq_eq,sum_add_distrib,qT c (λ v=>x v^2)];simp only[Real.norm_eq_abs,sq_abs];ring
   have h4:⟪treeH b c x,y⟫=⟪x,treeH b c y⟫:=by rw[qU,real_inner_comm,qU];congr 1;exact sum_congr rfl λ v _=>by ring
   have h6:0<=⟪treeH b c x,x⟫:=by rw[qU];exact mul_nonneg (by positivity) (sum_nonneg λ v _=>by nlinarith)
   have h5:⟪treeH b c x,x⟫<=b*‖x‖^2:=by
    rw[qU];have h7:∑ v,(x v - x (treeMate c v))*(x v - x (treeMate c v))<=2*∑ v,(x v^2+x (treeMate c v)^2):=by rw[mul_sum];exact sum_le_sum λ v _=>by nlinarith[sq_nonneg (x v+x (treeMate c v))]
    nlinarith
   have h1:∀ u w:EV k L,⟪treeHAbs b c u,w⟫=⟪treeH b c u,w⟫+(b/2)*∑ v,if treeMate c v=v then u v*w v else 0:=λ u w=>by
    rw[PiLp.inner_apply,PiLp.inner_apply,mul_sum,<- sum_add_distrib];refine sum_congr rfl λ v _=>?_;rw[RCLike.inner_apply,RCLike.inner_apply,conj_trivial,conj_trivial,qR,qQ];split_ifs with hv
    . rw[hv];ring
    . ring
   refine ⟨h4,h6,h5,by rw[h1,real_inner_comm (treeHAbs b c y) x,h1,<- real_inner_comm (treeH b c y),h4];congr 2;exact sum_congr rfl λ v _=>by split_ifs<;>ring,
    by rw[h1];have:0<=∑ v,if treeMate c v=v then x v*x v else 0:=sum_nonneg λ v _=>by split_ifs<;>[exact mul_self_nonneg _;rfl]
       nlinarith,
    by rw[h1,qU]
       have ht:(b/4)*∑ v,(x v - x (treeMate c v))*(x v - x (treeMate c v))+(b/2)*∑ v,(if treeMate c v=v then x v*x v else 0)<=(b/2)*∑ v,(x v^2+x (treeMate c v)^2):=by
        rw[mul_sum,mul_sum,mul_sum,<- sum_add_distrib];refine sum_le_sum λ v _=>?_;split_ifs with hv
        . rw[hv];nlinarith[sq_nonneg (x v)]
        . nlinarith[sq_nonneg (x v+x (treeMate c v))]
       rw[h2] at ht;linarith⟩
 . intro x y
   have h0:∀ u w:EV k L,⟪treeH0 b u,w⟫=∑ v,if v.1.1.1=L then b*u v*w v else 0:=λ u w=>by
    rw[PiLp.inner_apply];exact sum_congr rfl λ v _=>by rw[RCLike.inner_apply,conj_trivial,qS];split_ifs<;>ring
   refine ⟨by rw[h0,real_inner_comm,h0];exact sum_congr rfl λ v _=>by split_ifs<;>ring,
    by rw[h0];exact sum_nonneg λ v _=>by split_ifs<;>[(rw[mul_assoc];exact mul_nonneg h3.le (mul_self_nonneg _));rfl],
    by rw[h0,EuclideanSpace.norm_sq_eq,mul_sum];exact sum_le_sum λ v _=>by simp only[Real.norm_eq_abs,sq_abs];split_ifs<;>[nlinarith;exact mul_nonneg h3.le (sq_nonneg _)]⟩
lemma qV {k L:ℕ} (β η : ℝ) (c:Fin k) (x:EV k L) (v:TV k L) : (x - η•treeHAbs β c x) v=if treeMate c v=v then ((2 - β*η)/2)*x v else ((2 - β*η)/2)*x v+(1 - (2 - β*η)/2)*x (treeMate c v):=by
 simp only[PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,qR];split_ifs<;>ring
lemma qW {k L:ℕ} {β η : ℝ} (h4:0<β) (h3:0<η) (h2:β*η<2) (c:Fin k) (x:EV k L) (w:TV k L) (hw:treeMate c w=w) : (1 - ((2 - β*η)/2)^2)*x w^2<=‖x‖^2 - ‖x - η•treeHAbs β c x‖^2:=by
 set d:=2 - β*η;have h8:0<d:=(by linarith);have h0:0<β*η:=mul_pos h4 h3;rw[EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,<- sum_sub_distrib];have h1:∑ v:TV k L,(if treeMate c v=v then (0:ℝ) else x v^2 - x (treeMate c v)^2)=0:=by
  have h9:=qT c (λ v=>if treeMate c v=v then (0:ℝ) else x v^2 - x (treeMate c v)^2);have h6:∑ v:TV k L,(if treeMate c (treeMate c v)=treeMate c v then (0:ℝ) else x (treeMate c v)^2 - x (treeMate c (treeMate c v))^2)=
      -(∑ v,if treeMate c v=v then (0:ℝ) else x v^2 - x (treeMate c v)^2):=by
   rw[<- sum_neg_distrib];refine sum_congr rfl λ v _=>?_;rw[qM];by_cases hv:treeMate c v=v
   . rw[if_pos hv.symm,if_pos hv,neg_zero]
   . rw[if_neg (Ne.symm hv),if_neg hv];ring
  linarith
 let g:TV k L->ℝ:=λ v=>if treeMate c v=v then (1 - (d/2)^2)*x v^2 else (d*(2 - d)/4)*(x v - x (treeMate c v))^2;have h7:∑ v,(‖x v‖^2 - ‖(x - η•treeHAbs β c x) v‖^2)=∑ v,g v:=by
  have h5:∀ v,‖x v‖^2 - ‖(x - η•treeHAbs β c x) v‖^2=g v+(1 - d/2)*(if treeMate c v=v then 0 else x v^2 - x (treeMate c v)^2):=λ v=>by
   simp only[Real.norm_eq_abs,sq_abs,qV,g];dsimp only [d];split_ifs<;>ring
  simp_rw [h5,sum_add_distrib,<- mul_sum,h1,mul_zero,add_zero]
 rw[h7,<- show g w=(1 - (d/2)^2)*x w^2 by dsimp[g];rw[if_pos hw]];exact single_le_sum (f:=g) (λ v _=>by dsimp[g];split_ifs<;>exact mul_nonneg (by nlinarith) (sq_nonneg _)) (mem_univ w)
def qX {k L:ℕ} : ∀ {n:ℕ},(Fin n->Fin k)->Option (TV k L)
  | 0,_=>some treeRoot
  | _+1,ω=>match qX (Fin.init ω) with
    | none=>none
    | some v=>let c:=ω (Fin.last _);if v.1.1.1<L/\treeLast? v≠some c then some (treeMate c v) else none
lemma qY {L k:ℕ} (h6:8<=L) (hk:2*L<=k):exp (-(1/2:ℝ))<=(1 - 1/(k:ℝ))^(L - 1):=by
 have h2:(2*(L:ℝ))<=k:=by exact_mod_cast hk
 have h5:(8:ℝ)<=L:=by exact_mod_cast h6
 have h0:(16:ℝ)<=k:=(by linarith);have h3:=one_div_le_one_div_of_le (by positivity) h2;have h4:0<1 - 1/(k:ℝ):=by linarith[one_div_le_one_div_of_le (by norm_num:(0:ℝ)<16) h0]
 rw[<- exp_log (pow_pos h4 (L - 1)),log_pow];apply exp_le_exp.mpr;have h7:=qH (by positivity:0<=1/(k:ℝ)) (by linarith[one_div_le_one_div_of_le (by norm_num:(0:ℝ)<16) h0]);have h1:=ml (show -(1/(2*(L:ℝ))) - (1/(2*(L:ℝ)))^2<=log (1 - 1/(k:ℝ)) by linarith[pl (by positivity) h3 2]) (q1 (L - 1));rw[q3 (by omega:1<=L),Nat.cast_one] at h1 ⊢;have h8:(0:ℝ)<L:=(by linarith);have:((L:ℝ) - 1)*(-(1/(2*(L:ℝ))) - (1/(2*(L:ℝ)))^2) - (-(1/2:ℝ))=((L:ℝ)+1)/(4*(L:ℝ)^2):=(by field_simp; ring);linarith[show (0:ℝ)<=((L:ℝ)+1)/(4*(L:ℝ)^2) by positivity]
lemma qZ {k L:ℕ} (hk:1<=k):∀ (n:ℕ),n<=L-> iidExpect (λ _:Fin k=>(1:ℝ)/(k:ℝ)) (λ w:Fin n->Fin k=>if (qX (L:=L) w).isSome then 1 else 0)=(1 - 1/(k:ℝ))^(n - 1):=by
 have h6:(0:ℝ)<k:=q0 (by omega);have h3:∀ (m:ℕ) (w:Fin m->Fin k) (v:TV k L),qX w=some v->v.1.1.1=m:=by
  intro m;induction m with
  | zero=>intro w v h;simp only [qX,Option.some.injEq] at h;rw[<- h];rfl
  | succ m ihm=>
   intro w v h;simp only [qX] at h;cases hp:qX (Fin.init w) with
   | none=>rw[hp] at h;simp at h
   | some u=>rw[hp] at h;dsimp only at h;split_ifs at h with hc;simp only [Option.some.injEq] at h;rw[<- h,(qO _ u hc.1 hc.2).1,ihm _ u hp]
 intro n;induction n with
 | zero=>intro _;simp[iidExpect,iidProb,qX]
 | succ n ih=>
  intro hn;have h5:∀ w:Fin n->Fin k,∑ c:Fin k,(1/(k:ℝ))*(if (qX (L:=L) (Fin.snoc (α:=λ _=>Fin k) w c)).isSome then (1:ℝ) else 0)=
      (if n=0 then 1 else 1 - 1/(k:ℝ))*(if (qX (L:=L) w).isSome then (1:ℝ) else 0):=λ w=>by
   have hi:∀ c:Fin k,Fin.init (Fin.snoc (α:=λ _=>Fin k) w c)=w:=λ c=>by ext i;simp[Fin.init,Fin.snoc]
   cases hw:qX (L:=L) w with
   | none=>simp only[Option.isSome_none,Bool.false_eq_true,↓reduceIte,mul_zero];exact sum_eq_zero λ c _=>by simp[qX,hi,hw]
   | some v=>
    simp only[Option.isSome_some,↓reduceIte,mul_one];have hv:=h3 n w v hw;have h4:v.1.1.1<L:=(by omega);by_cases h0:n=0
    . rw[if_pos h0];simp[qX,hi,hw,h4,show treeLast? v=none by simp[treeLast?,hv,h0]];field_simp
    . rw[if_neg h0];set c0:=v.1.2 ⟨v.1.1.1 - 1,(by omega)⟩;have h1:treeLast? v=some c0:=by simp[treeLast?,show 0<v.1.1.1 by omega,c0]
      have h2:∀ c:Fin k,(1/(k:ℝ))*(if (qX (L:=L) (Fin.snoc (α:=λ _=>Fin k) w c)).isSome then (1:ℝ) else 0)=if c=c0 then 0 else 1/(k:ℝ):=λ c=>by
       simp only[qX,hi,hw,Fin.snoc_last,h4,true_and,h1,ne_eq,Option.some.injEq];by_cases hc:c=c0
       . subst hc;simp
       . rw[if_pos (Ne.symm hc),if_neg hc];simp
      simp_rw [h2,sum_ite,sum_const_zero,zero_add,sum_const,nsmul_eq_mul];rw[show (univ.filter (λ c:Fin k=>c≠c0)).card=k - 1 by rw[show univ.filter (λ c:Fin k=>c≠c0)=univ.erase c0 by ext c;simp[mem_erase],card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin],q3 hk,Nat.cast_one];field_simp
  rw[qq _ _ _ h5,ql,ih (by omega)];by_cases h0:n=0
  . subst h0;simp
  . rw[if_neg h0,<- pow_succ',show n - 1+1=n by omega,Nat.add_sub_cancel]
def theoremA3_part1_distance_decrease_stmt : Prop :=
  ∀ (β η : ℝ), 0 < β → 0 < η → 2 - β * η ∈ Set.Ioc (0 : ℝ) (1 / 16) →
    let δ := 2 - β * η; let L' := Nat.floor (1 / (2 * δ)); let k' := 2 * L'; let T := L' + 1
    let p : Fin k' → ℝ := fun _ => 1 / (k' : ℝ)
    let x₁ : EuclideanSpace ℝ (TreeVertex k' L') := EuclideanSpace.single treeRoot 1
    let d_T := iidExpect p (fun ω : Fin L' → Fin k' => ‖quadTraj (treeHAbs β) η x₁ 0 ω‖ ^ 2)
    let d_next := iidExpect p (fun ω : Fin T → Fin k' => ‖quadTraj (treeHAbs β) η x₁ 0 ω‖ ^ 2)
    (∀ c, 0 ≤ p c) ∧ ∑ c : Fin k', p c = 1 ∧ ‖x₁‖ = 1 ∧
    1 / (8 * exp (3 / 2)) * ‖x₁‖ ^ 2 ≤ d_T - d_next ∧
    1 / (16 * exp (3 / 2) * δ * (T : ℝ)) * ‖x₁‖ ^ 2 ≤ d_T - d_next
theorem theoremA3_part1_distance_decrease : theoremA3_part1_distance_decrease_stmt := by
 intro b e hl hn h0;set d:=2 - b*e;have hg:=h0.1;have hk:=h0.2;have h7:b*e<2:=(by linarith);set L':=Nat.floor (1/(2*d));have hA:8<=L':=Nat.le_floor (by rw[le_div_iff₀ (by positivity)];push_cast;linarith);have hb:=Nat.floor_le (by positivity:0<=1/(2*d));have hd:1/(2*d)<((L'+1:ℕ):ℝ):=by push_cast;exact Nat.lt_floor_add_one _
 set k':=2*L';have hi:=q0 (show 0<k' by omega);set T:=L'+1;let p:Fin k'->ℝ:=λ _=>1/(k':ℝ);have hp:∀ c:Fin k',0<=p c:=λ _=>by positivity
 have h3:∑ c:Fin k',p c=1:=by simp[p];field_simp
 let g:EV k' L':=es treeRoot 1;have hh:‖g‖=1:=by simp[g,es]
 let Q:∀ {n:ℕ},(Fin n->Fin k')->EV k' L':=quadTraj (treeHAbs b) e g 0;have hj:∀ {n:ℕ} (f:Fin n->Fin k'),(∀ v,0<=Q f v)/\∀ v,qX (L:=L') f=some v->v.1.1.1=n/\(1 - d/2)^n<=Q f v:=by
  intro n;induction n with
  | zero=>intro f;exact ⟨λ v=>by simp only[Q,quadTraj,g,es,EuclideanSpace.single_apply];split_ifs<;>norm_num,λ v hv=>by simp only [qX,Option.some.injEq] at hv;rw[<- hv];simp[Q,quadTraj,g,es,treeRoot]⟩
  | succ n ih=>
   intro f;obtain ⟨hf,ha⟩:=ih (Fin.init f);refine ⟨λ v=>by simp only[Q,quadTraj,sub_zero,qV];split_ifs<;>[exact mul_nonneg (by linarith) (hf v);exact add_nonneg (mul_nonneg (by linarith) (hf v)) (mul_nonneg (by linarith) (hf _))],λ v hv=>?_⟩
   simp only [qX] at hv;cases h6:qX (Fin.init f) with
   | none=>rw[h6] at hv;simp at hv
   | some u=>
    rw[h6] at hv;dsimp only at hv;split_ifs at hv with hc;simp only [Option.some.injEq] at hv;obtain ⟨hr,hs⟩:=ha u h6;have hm:=qO (f (Fin.last n)) u hc.1 hc.2;refine ⟨by rw[<- hv,hm.1,hr],?_⟩;simp only[Q,quadTraj,sub_zero,qV];have hu:treeMate (f (Fin.last n)) v≠v:=by rw[<- hv,qM];intro h;have:=congrArg (λ w:TV k' L'=>w.1.1.1) h;dsimp at this;rw[hm.1] at this;omega
    rw[if_neg hu,<- hv,qM,pow_succ'];linarith[ml hs (show 0<=1 - d/2 by linarith),mul_nonneg (show 0<=d/2 by linarith) (hf (treeMate (f (Fin.last n)) u))]
 have he:∀ (f:Fin L'->Fin k') (c:Fin k'),0<=‖Q f‖^2 - ‖Q f - e•treeHAbs b c (Q f)‖^2:=λ f c=>by
  have hv:=(theoremA3_tree_hessians_valid k' L' b hl).1 c;have:=ml (qt (treeHAbs b c) b (λ u w=>(hv u w).2.2.2.1) (λ u=>(hv u u).2.2.2.2.1) (λ u=>(hv u u).2.2.2.2.2) (Q f)) (sq_nonneg e);have h2:0<=e*d*⟪treeHAbs b c (Q f),Q f⟫:=mul_nonneg (by positivity) (hv (Q f) (Q f)).2.2.2.2.1;rw[qa];dsimp only [d] at h2;linarith
 have ht:∀ f:Fin L'->Fin k',(if (qX (L:=L') f).isSome then (1:ℝ) else 0)*(((k' - 1:ℕ):ℝ)/k'*(1 - (d/2)^2)*(1 - d/2)^(2*L'))<=∑ c:Fin k',p c*(‖Q f‖^2 - ‖Q f - e•treeHAbs b c (Q f)‖^2):=λ f=>by
  cases hw:qX (L:=L') f with
  | none=>simp only[Option.isSome_none,Bool.false_eq_true,↓reduceIte,zero_mul];exact sum_nonneg λ c _=>mul_nonneg (hp c) (he f c)
  | some w=>
   simp only[Option.isSome_some,↓reduceIte,one_mul];obtain ⟨ho,hq⟩:=(hj f).2 w hw;set c0:=w.1.2 ⟨w.1.1.1 - 1,(by omega)⟩;have h9:treeLast? w=some c0:=by simp[treeLast?,show 0<w.1.1.1 by omega,c0]
   calc _=∑ c∈univ.erase c0,p c*((1 - (d/2)^2)*(1 - d/2)^(2*L')):=by symm;simp only[p];rw[sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul];ring
     _<=∑ c∈univ.erase c0,p c*(‖Q f‖^2 - ‖Q f - e•treeHAbs b c (Q f)‖^2):=sum_le_sum λ c hc=>ml ((ml (by rw[pow_mul'];exact pl (pow_nonneg (by linarith) L') hq 2) (by nlinarith)).trans (qW hl hn h7 c _ w ((qN c w).mpr ⟨ho,by rw[h9];simp[Ne.symm (mem_erase.mp hc).1]⟩))) (hp c)
     _<=_:=sum_le_sum_of_subset_of_nonneg (erase_subset _ _) λ c _ _=>mul_nonneg (hp c) (he f c)
 have hz:exp (-1:ℝ)<=(1 - d/2)^(2*L'):=by
  rw[<- exp_log (pow_pos (by linarith:0<1 - d/2) _),log_pow];apply exp_le_exp.mpr;have h1:=(mul_le_mul_of_nonpos_right (show ((2*L':ℕ):ℝ)<=1/d by push_cast;rw[le_div_iff₀ hg];rw[le_div_iff₀ (by positivity)] at hb;linarith) (by nlinarith:-(d/2) - (d/2)^2<=0)).trans (ml (qH (by linarith) (by linarith)) (q1 _));have:(1/d)*(-(d/2) - (d/2)^2)=-(1/2) - d/4:=(by field_simp; ring);linarith
 have h5:(1/8:ℝ)<=((k' - 1:ℕ):ℝ)/k'*(1 - (d/2)^2):=by
  have:(16:ℝ)<=k':=by exact_mod_cast (show 16<=k' by omega)
  have:(1/2:ℝ)<=((k' - 1:ℕ):ℝ)/k':=by rw[q3 (by omega:1<=k'),Nat.cast_one,le_div_iff₀ hi];linarith
  have:(1/2:ℝ)<=1 - (d/2)^2:=(by nlinarith)
  nlinarith
 have h8:=mul_le_mul (qY hA (le_refl _)) (mul_le_mul h5 hz (exp_pos _).le (by positivity)) (by positivity)
  (pow_nonneg (by linarith[one_div_le_one_div_of_le (by norm_num:(0:ℝ)<16) (show (16:ℝ)<=k' by exact_mod_cast (show 16<=k' by omega))]) _)
 have hx:1/(16*exp (3/2)*d*(T:ℝ))<=1/(8*exp (3/2)):=by rw[div_le_div_iff₀ (by positivity) (by positivity)];rw[div_lt_iff₀ (by positivity)] at hd;nlinarith[exp_pos (3/2)]
 have h4:1/(8*exp (3/2))<=iidExpect p (λ f:Fin L'->Fin k'=>‖Q f‖^2) - iidExpect p (λ f:Fin T->Fin k'=>‖Q f‖^2):=by
  have hy:iidExpect p (λ f:Fin L'->Fin k'=>‖Q f‖^2) - iidExpect p (λ f:Fin T->Fin k'=>‖Q f‖^2)=
      iidExpect p (λ f:Fin L'->Fin k'=>∑ c:Fin k',p c*(‖Q f‖^2 - ‖Q f - e•treeHAbs b c (Q f)‖^2)):=by
   rw[show T=L'+1 from rfl,qp];unfold iidExpect;rw[<- sum_sub_distrib];refine sum_congr rfl λ f _=>?_;have he:∀ c,Q (Fin.snoc (α:=λ _=>Fin k') f c)=Q f - e•treeHAbs b c (Q f):=λ c=>by simp only[Q,quadTraj,sub_zero,Fin.snoc_last];rw[show Fin.init (Fin.snoc (α:=λ _=>Fin k') f c)=f by ext i;simp[Fin.init,Fin.snoc]]
   simp_rw [he];rw[<- mul_sub];congr 1;conv_lhs=>rw[show ‖Q f‖^2=∑ c:Fin k',p c*‖Q f‖^2 by rw[<- sum_mul,h3,one_mul]]
   rw[<- sum_sub_distrib];exact sum_congr rfl λ c _=>(mul_sub _ _ _).symm
  rw[hy];have h6:=qZ (k:=k') (L:=L') (by omega) L' le_rfl
  calc 1/(8*exp (3/2))=exp (-(1/2:ℝ))*((1/8:ℝ)*exp (-1:ℝ)):=by rw[one_div,mul_inv,<- exp_neg,show -(3/2:ℝ)=-(1/2:ℝ)+(-1:ℝ) by norm_num,exp_add];ring
    _<=(1 - 1/(k':ℝ))^(L' - 1)*(((k' - 1:ℕ):ℝ)/k'*(1 - (d/2)^2)*(1 - d/2)^(2*L')):=by rw[show ((k' - 1:ℕ):ℝ)/k'*(1 - (d/2)^2)*(1 - d/2)^(2*L')=(((k' - 1:ℕ):ℝ)/k'*(1 - (d/2)^2))*(1 - d/2)^(2*L') by ring];exact h8
    _<=_:=by unfold iidExpect at h6 ⊢;rw[<- h6,sum_mul];exact sum_le_sum λ f _=>by rw[mul_assoc];exact ml (ht f) (qf hp f)
 refine ⟨hp,h3,hh,by rw[hh,one_pow,mul_one];exact h4,by rw[hh,one_pow,mul_one];exact hx.trans h4⟩
noncomputable def a3Prob (k : ℕ) (p : ℝ) : OK k → ℝ | none => 1 - p | some _ => p / (k : ℝ)
noncomputable def a3Hess {k L : ℕ} (β : ℝ) : OK k → EV k L →ₗ[ℝ] EV k L | none => treeH0 β | some c => treeH β c

lemma z0 {k:ℕ} {p:ℝ} (h1:0<=p) (h0:p<=1) (z:OK k):0<=a3Prob k p z:=by cases z<;>simp[a3Prob]<;>[linarith;positivity]
lemma z1 {k:ℕ} (hk:1<=k) (p:ℝ):∑ z:OK k,a3Prob k p z=1:=by have:(0:ℝ)<k:=q0 (by omega);rw[Fintype.sum_option];simp[a3Prob];field_simp;ring
lemma z2 {k L:ℕ} (β η : ℝ) (c:Fin k) (x:EV k L) (v:TV k L):(x - η•treeH β c x) v=((2 - β*η)/2)*x v+(1 - (2 - β*η)/2)*x (treeMate c v):=by
 simp only[PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,qQ];ring
lemma z3 {k L:ℕ} (β η : ℝ) (x:EV k L) (v:TV k L):(x - η•treeH0 β x) v=if v.1.1.1=L then (1 - β*η)*x v else x v:=by
 simp only[PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,qS];split_ifs<;>ring
def z4 {k L:ℕ} : ∀ {n:ℕ},(Fin n->OK k)->Option (TV k L × ℕ)
  | 0,_=>some (treeRoot,0)
  | _+1,ω=>match z4 (Fin.init ω) with
    | none=>none
    | some (v,r)=>if v.1.1.1<L then match ω (Fin.last _) with
        | none=>some (v,0) | some c=>if treeLast? v≠some c then some (treeMate c v,0) else none
      else match ω (Fin.last _) with
        | none=>some (v,r+1) | some c=>if treeLast? v≠some c then some (v,r+1) else none
abbrev z5 {k n:ℕ} (w:Fin n->OK k) (z:OK k):Fin (n+1)->OK k:=Fin.snoc (α:=λ _=>OK k) w z
lemma z6 {k L n:ℕ} (w:Fin n->OK k) (z:OK k) : z4 (L:=L) (z5 w z)=match z4 (L:=L) w with
    | none=>none
    | some (v,r)=>if v.1.1.1<L then match z with | none=>some (v,0) | some c=>if treeLast? v≠some c then some (treeMate c v,0) else none
      else match z with | none=>some (v,r+1) | some c=>if treeLast? v≠some c then some (v,r+1) else none:=by
 conv_lhs=>unfold z4
 rw[show Fin.init (z5 w z)=w by ext i;simp[z5,Fin.init,Fin.snoc]];simp only[z5,Fin.snoc_last]
def z7 {k L n:ℕ} (ω : Fin n->OK k):ℝ:=match z4 (L:=L) ω with | some (v,_)=>if v.1.1.1=0 then 1 else 0 | _=>0
def z8 {k L n:ℕ} (j:ℕ) (c:Fin k) (ω : Fin n->OK k):ℝ:=match z4 (L:=L) ω with | some (v,_)=>if v.1.1.1=j/\treeLast? v=some c then 1 else 0 | _=>0
def z9 {k L n:ℕ} (j:ℕ) (c:Fin k) (ω : Fin n->OK k):ℝ:=match z4 (L:=L) ω with | some (v,_)=>if v.1.1.1=j/\treeLast? v≠some c then 1 else 0 | _=>0
def za {k L n:ℕ} (r:ℕ) (ω : Fin n->OK k):ℝ:=match z4 (L:=L) ω with | some (v,r')=>if v.1.1.1=L/\r'=r then 1 else 0 | _=>0
lemma zb {k L:ℕ} {β η : ℝ} (hd:0<β) (hb:0<η) (hc:β*η<2) (hL:1<=L) :
    let d:=2 - β*η;let e:EV k L:=es treeRoot 1;∀ {n:ℕ} (b:Fin n->OK k) (v:TV k L) (r:ℕ),z4 b=some (v,r)->
      (v.1.1.1<L->r=0/\(∀ u,0<=quadTraj (a3Hess β) η e 0 b u)/\(∀ u,v.1.1.1<u.1.1.1->quadTraj (a3Hess β) η e 0 b u=0)/\(1 - d/2)^v.1.1.1<=quadTraj (a3Hess β) η e 0 b v)/\
      (v.1.1.1=L->(1 - d/2)^L*|1 - d|^r<=|quadTraj (a3Hess β) η e 0 b v|):=by
 set d:=2 - β*η;have hf:0<d:=(by linarith);have h1:0<=1 - d/2:=by dsimp only [d];linarith[mul_pos hd hb]
 have ha:|1 - d|<=1:=by rw[abs_le];constructor<;>linarith[mul_pos hd hb]
 let e:EV k L:=es treeRoot 1;dsimp only;intro n;induction n with
 | zero=>
  intro b v r h;simp only [z4,Option.some.injEq,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩;refine ⟨λ _=>⟨rfl,λ u=>by simp only[quadTraj,es,EuclideanSpace.single_apply];split_ifs<;>norm_num,
   λ u hu=>by
    have:u≠treeRoot:=λ h=>by subst h;simp[treeRoot] at hu
    simp[quadTraj,es,EuclideanSpace.single_apply,this],by simp[quadTraj,es,treeRoot]⟩,λ h=>by simp[treeRoot] at h;omega⟩
 | succ n ih=>
  intro b v r h;simp only [z4] at h;cases hpr:z4 (Fin.init b) with
  | none=>rw[hpr] at h;simp at h
  | some p=>
   rcases p with ⟨u,r0⟩;rw[hpr] at h;dsimp only at h;obtain ⟨hi,hl⟩:=ih (Fin.init b) u r0 hpr;set xp:=quadTraj (a3Hess β) η e 0 (Fin.init b);have h5:quadTraj (a3Hess β) η e 0 b=xp - η•a3Hess β (b (Fin.last n)) xp:=by simp only[quadTraj,sub_zero];rfl
   split_ifs at h with hlt
   . obtain ⟨_,h6,h0,h4⟩:=hi hlt;cases hω : b (Fin.last n) with
     | none=>
      rw[hω] at h;simp only [Option.some.injEq,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩;have h9:xp - η•treeH0 β xp=xp:=by ext w;rw[z3];split_ifs with hw<;>[rw[h0 w (by omega),mul_zero];rfl]
      rw[h5,hω];dsimp only [a3Hess];rw[h9];exact ⟨λ _=>⟨rfl,h6,h0,h4⟩,λ h=>by omega⟩
     | some c=>
      rw[hω] at h;dsimp only at h;split_ifs at h with hne;simp only [Option.some.injEq,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩;have he:=qO c u hlt hne;rw[h5,hω];dsimp only [a3Hess];have h8:∀ w,0<=(xp - η•treeH β c xp) w:=λ w=>by rw[z2];exact add_nonneg (mul_nonneg (by linarith) (h6 w)) (mul_nonneg h1 (h6 _))
      have h3:(1 - d/2)^(u.1.1.1+1)<=(xp - η•treeH β c xp) (treeMate c u):=by rw[z2,qM,pow_succ'];linarith[ml h4 h1,mul_nonneg (show 0<=d/2 by linarith) (h6 (treeMate c u))]
      refine ⟨λ _=>⟨rfl,h8,λ w hw=>?_,by rw[he.1];exact h3⟩,λ heq=>by rw[pow_zero,mul_one];rw[he.1] at heq;exact (show (1 - d/2)^L<=(xp - η•treeH β c xp) (treeMate c u) by rwa [heq] at h3).trans (le_abs_self _)⟩
      rw[z2,h0 w (by omega),h0 (treeMate c w) (by have:=(qP c w).2;omega)];ring
   . have h7:u.1.1.1=L:=by have:=u.1.1.isLt;omega
     have h2:=hl h7;cases hω : b (Fin.last n) with
     | none=>
      rw[hω] at h;simp only [Option.some.injEq,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩;rw[h5,hω];dsimp only [a3Hess];refine ⟨λ h=>by omega,λ _=>?_⟩;rw[z3,if_pos h7,show 1 - β*η=-(1 - d) by ring,abs_mul,abs_neg,pow_succ]
      calc _=|1 - d| *((1 - d/2)^L*|1 - d|^r0):=(by ring)
        _<=|1 - d| *|xp u|:=ml h2 (abs_nonneg _)
     | some c=>
      rw[hω] at h;dsimp only at h;split_ifs at h with hne;simp only [Option.some.injEq,Prod.mk.injEq] at h;rcases h with ⟨rfl,rfl⟩;rw[h5,hω];dsimp only [a3Hess];refine ⟨λ h=>by omega,λ _=>?_⟩
      rw[z2,(qN c u).mpr ⟨h7,hne⟩,show (d/2)*xp u+(1 - d/2)*xp u=xp u by ring,pow_succ]
      calc _<=(1 - d/2)^L*(|1 - d|^r0*1):=ml (ml ha (pow_nonneg (abs_nonneg _) _)) (pow_nonneg h1 _)
        _=(1 - d/2)^L*|1 - d|^r0:=(by ring)
        _<=|xp u|:=h2
lemma zc {k L:ℕ} {p:ℝ} (hk:1<=k) (hL:2<=L) : ∀ (n:ℕ), iidExpect (a3Prob k p) (z7 (k:=k) (L:=L) (n:=n))=(1 - p)^n/\ (∀ (j:ℕ),1<=j->j<L->∀ c:Fin k,iidExpect (a3Prob k p) (z8 (k:=k) (L:=L) (n:=n) j c)= (1/(k:ℝ))*(Nat.choose n j:ℝ)*p^j*(1 - p)^(n - j)*(1 - 1/(k:ℝ))^(j - 1))/\ (∀ (r:ℕ),L+r<=n->iidExpect (a3Prob k p) (za (k:=k) (L:=L) (n:=n) r)= (Nat.choose (n - r - 1) (L - 1):ℝ)*p^L*(1 - p)^(n - r - L)*(1 - 1/(k:ℝ))^(L - 1)*(1 - p/(k:ℝ))^r):=by
 have hx:(0:ℝ)<k:=q0 (by omega);let P:=a3Prob k p;have h4:∀ c0:Fin k,∑ z:OK k,P z*(if z≠some c0 then (1:ℝ) else 0)=1 - p/(k:ℝ):=λ c0=>by
  have h1:∀ z:OK k,P z*(if z≠some c0 then (1:ℝ) else 0)=P z - if z=some c0 then P z else 0:=λ z=>by split_ifs<;>simp_all
  simp_rw [h1,sum_sub_distrib,P,z1 hk p,sum_ite_eq'];simp[a3Prob]
 have h6:∀ (v:TV k L),0<v.1.1.1->∃ c:Fin k,treeLast? v=some c:=λ v hv=>⟨v.1.2 ⟨v.1.1.1 - 1,(by omega)⟩,by simp[treeLast?,hv]⟩;intro n;induction n with
 | zero=>exact ⟨by simp[iidExpect,iidProb,z7,z4,treeRoot],λ j hj _ c=>by simp[iidExpect,iidProb,z8,z4,treeRoot,show 0≠j by omega,Nat.choose_eq_zero_of_lt hj],λ r hr=>by omega⟩
 | succ n ih=>
  obtain ⟨ih0,ihi,ihl⟩:=ih;have h5:∀ (j:ℕ),j<L->∀ c:Fin k,iidExpect P (z9 (k:=k) (L:=L) (n:=n) j c)=
      if j=0 then (1 - p)^n else (Nat.choose n j:ℝ)*p^j*(1 - p)^(n - j)*(1 - 1/(k:ℝ))^j:=λ j hi c=>by
   by_cases hn:j=0
   . subst hn;rw[if_pos rfl,<- ih0];unfold iidExpect;refine sum_congr rfl λ d _=>congrArg _ ?_
     simp only[z9,z7];cases z4 (L:=L) d with
     | none=>rfl
     | some vr=>rcases vr with ⟨v,_⟩;by_cases ho:v.1.1.1=0<;>simp[ho,treeLast?]
   . rw[if_neg hn]
     have hd:∀ d,z9 (L:=L) (n:=n) j c d=∑ c'∈univ.erase c,z8 (L:=L) (n:=n) j c' d:=λ d=>by
      simp only[z9,z8];cases z4 (L:=L) d with
      | none=>simp
      | some vr=>
       rcases vr with ⟨v,_⟩;by_cases hg:v.1.1.1=j
       . obtain ⟨c0,hf⟩:=h6 v (by omega);by_cases hl:c0=c
         . subst hl;simp only[hg,hf,ne_eq,not_true_eq_false,and_false,↓reduceIte,true_and,Option.some.injEq]
           exact (sum_eq_zero λ c' hc'=>if_neg (Ne.symm (mem_erase.mp hc').1)).symm
         . simp only[hg,hf,ne_eq,Option.some.injEq,hl,not_false_eq_true,and_self,↓reduceIte,true_and]
           rw[sum_eq_single c0 (λ b _ h=>if_neg h.symm) (λ h=>absurd (mem_erase.mpr ⟨hl,mem_univ _⟩) h)];simp
       . simp[hg]
     have hu:iidExpect P (z9 (k:=k) (L:=L) (n:=n) j c)=∑ c'∈univ.erase c,iidExpect P (z8 (k:=k) (L:=L) (n:=n) j c'):=by unfold iidExpect;simp_rw [hd,mul_sum];exact sum_comm
     rw[hu,sum_congr rfl λ c' _=>ihi j (by omega) hi c',sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul,q3 hk,Nat.cast_one,
      show (1 - 1/(k:ℝ))^j=(1 - 1/(k:ℝ))^(j - 1)*(1 - 1/(k:ℝ)) by rw[<- pow_succ,show j - 1+1=j by omega]];field_simp
  refine ⟨?_,?_,?_⟩
  . have h7:∀ d:Fin n->OK k,∑ z,P z*z7 (L:=L) (z5 d z)=(1 - p)*z7 (L:=L) d:=λ d=>by
     rw[Fintype.sum_option];simp only[z7];cases hw:z4 (L:=L) d with
     | none=>simp[z6,hw]
     | some vr=>
      rcases vr with ⟨v,r⟩;have hp:∑ c:Fin k,P (some c)*(match z4 (L:=L) (z5 d (some c)) with | some (w,_)=>if w.1.1.1=0 then (1:ℝ) else 0 | _=>0)=0:=sum_eq_zero λ c _=>by
       simp only[z6,hw];split_ifs with h0 h3<;>dsimp only
       . rw[if_neg (by rw[(qO c v h0 h3).1];omega)];ring
       . ring
       . rw[if_neg (by omega)];ring
       . ring
      rw[hp,add_zero];simp only[z6,hw,P,a3Prob];by_cases h0:v.1.1.1<L<;>simp[h0]
    rw[qq P _ _ h7,ql,ih0,pow_succ']
  . intro j hj hi c
    have h7:∀ d:Fin n->OK k,∑ z,P z*z8 (L:=L) j c (z5 d z)=(1 - p)*z8 (L:=L) (n:=n) j c d+(p/(k:ℝ))*z9 (L:=L) (n:=n) (j - 1) c d:=λ d=>by
     rw[Fintype.sum_option];simp only[z8,z9];cases hw:z4 (L:=L) d with
     | none=>simp[z6,hw]
     | some vr=>
      rcases vr with ⟨v,r⟩;have h1:P none*(match z4 (L:=L) (z5 d none) with | some (w,_)=>if w.1.1.1=j/\treeLast? w=some c then (1:ℝ) else 0 | _=>0)=
          (1 - p)*(if v.1.1.1=j/\treeLast? v=some c then (1:ℝ) else 0):=by simp only[z6,hw,P,a3Prob];by_cases h0:v.1.1.1<L<;>simp[h0]
      have h2:∑ c':Fin k,P (some c')*(match z4 (L:=L) (z5 d (some c')) with | some (w,_)=>if w.1.1.1=j/\treeLast? w=some c then (1:ℝ) else 0 | _=>0)=
          (p/(k:ℝ))*(if v.1.1.1=j - 1/\treeLast? v≠some c then (1:ℝ) else 0):=by
       rw[sum_eq_single c]
       . simp only[z6,hw,P,a3Prob];by_cases h0:v.1.1.1<L<;>by_cases h3:treeLast? v≠some c
         . rw[if_pos h0]; rw[if_pos h3];have hd:=qO c v h0 h3;simp only[hd.1,hd.2,and_true];congr 1
           by_cases hv:v.1.1.1=j - 1<;>[rw[if_pos (by omega),if_pos ⟨hv,h3⟩];rw[if_neg (by omega),if_neg (λ h=>hv h.1)]]
         . simp[h0,h3]
         . rw[if_neg h0]; rw[if_pos h3]; dsimp only; rw[if_neg (λ h=>h0 (by have:=h.1;omega)),if_neg (λ h=>h0 (by have:=h.1;omega))]
         . simp[h0,h3]
       . intro c' _ hh;simp only[z6,hw];by_cases h0:v.1.1.1<L<;>by_cases hb:treeLast? v≠some c'
         . rw[if_pos h0]; rw[if_pos hb]; dsimp only; have hd:=qO c' v h0 hb;rw[if_neg (λ h:(treeMate c' v).1.1.1=j/\treeLast? (treeMate c' v)=some c=>hh (Option.some.inj (hd.2.symm.trans h.2)))];ring
         . simp[h0,hb]
         . rw[if_neg h0]; rw[if_pos hb]; dsimp only; rw[if_neg (λ h=>h0 (by have:=h.1;omega))];ring
         . simp[h0,hb]
       . intro h;exact absurd (mem_univ c) h
      rw[h1,h2]
    rw[qq P _ _ h7,qi,ql,ql,ihi j hj hi c,h5 (j - 1) (by omega) c];by_cases ha:n<j
    . rw[Nat.choose_eq_zero_of_lt ha];by_cases hs:n=j - 1
      . subst hs;rw[show Nat.choose (j - 1+1) j=1 by rw[show j - 1+1=j by omega,Nat.choose_self],show j - 1+1 - j=0 by omega,show j - 1 - (j - 1)=0 by omega]
        by_cases h8:j - 1=0
        . rw[if_pos h8,show j=1 by omega];simp;ring
        . rw[if_neg h8,Nat.choose_self];simp only[Nat.cast_zero,Nat.cast_one,zero_mul,mul_zero,zero_add,pow_zero,mul_one,one_mul]
          rw[show p^j=p*p^(j - 1) by rw[<- pow_succ',show j - 1+1=j by omega]];ring
      . rw[Nat.choose_eq_zero_of_lt (show n+1<j by omega)];by_cases h8:j - 1=0
        . omega
        . rw[if_neg h8,Nat.choose_eq_zero_of_lt (show n<j - 1 by omega)];simp
    . have h9:(Nat.choose (n+1) j:ℝ)=(Nat.choose n j:ℝ)+(Nat.choose n (j - 1):ℝ):=by
       have:=Nat.choose_succ_succ n (j - 1);rw[show (j - 1).succ=j by omega] at this;exact_mod_cast (by linarith:Nat.choose (n+1) j=Nat.choose n j+Nat.choose n (j - 1))
      have hm:(1 - p)^(n+1 - j)=(1 - p)*(1 - p)^(n - j):=by rw[<- pow_succ',show n - j+1=n+1 - j by omega]
      have hq:p^j=p*p^(j - 1):=by rw[<- pow_succ',show j - 1+1=j by omega]
      by_cases h8:j - 1=0
      . rw[if_pos h8,show (1 - p)^n=(1 - p)*(1 - p)^(n - 1) by rw[<- pow_succ',show n - 1+1=n by omega],h9,hm,show j=1 by omega,Nat.choose_zero_right,Nat.cast_one];simp only[pow_one,Nat.sub_self,pow_zero,mul_one];ring
      . rw[if_neg h8,show n - (j - 1)=n+1 - j by omega,h9,hm,hq];ring
  . intro r hr;cases r with
    | zero=>
     have h7:∀ d:Fin n->OK k,∑ z,P z*za (L:=L) 0 (z5 d z)=∑ c:Fin k,(p/(k:ℝ))*z9 (L:=L) (n:=n) (L - 1) c d:=λ d=>by
      rw[Fintype.sum_option];simp only[za,z9];cases hw:z4 (L:=L) d with
      | none=>simp[z6,hw]
      | some vr=>
       rcases vr with ⟨v,r0⟩;have ht:P none*(match z4 (L:=L) (z5 d none) with | some (w,r')=>if w.1.1.1=L/\r'=0 then (1:ℝ) else 0 | _=>0)=0:=by
        simp only[z6,hw];split_ifs with h0<;>dsimp only<;>[rw[if_neg (λ h=>by have:=h.1;omega)];rw[if_neg (λ h=>Nat.succ_ne_zero r0 h.2)]]<;>ring
       rw[ht,zero_add];refine sum_congr rfl λ c _=>?_;simp only[z6,hw,P,a3Prob];by_cases h0:v.1.1.1<L<;>by_cases h3:treeLast? v≠some c
       . rw[if_pos h0]; rw[if_pos h3];have hd:=qO c v h0 h3;simp only[hd.1,and_true]
         by_cases hv:v.1.1.1=L - 1<;>[rw[if_pos (by omega),if_pos ⟨hv,h3⟩];rw[if_neg (by omega),if_neg (λ h=>hv h.1)]]
       . simp[h0,h3]
       . rw[if_neg h0]; rw[if_pos h3]; dsimp only; rw[if_neg (λ h=>Nat.succ_ne_zero r0 h.2),if_neg (λ h=>h0 (by have:=h.1;omega))]
       . simp[h0,h3]
     rw[qq P _ _ h7,qo];simp_rw [ql,h5 (L - 1) (by omega),if_neg (show L - 1≠0 by omega)];rw[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,show n+1 - 0 - 1=n by omega,show n+1 - 0 - L=n - (L - 1) by omega,pow_zero,mul_one,show p^L=p*p^(L - 1) by rw[<- pow_succ',show L - 1+1=L by omega]];field_simp
    | succ r=>
     have h7:∀ d:Fin n->OK k,∑ z,P z*za (L:=L) (r+1) (z5 d z)=(1 - p/(k:ℝ))*za (L:=L) (n:=n) r d:=λ d=>by
      simp only[za];cases hw:z4 (L:=L) d with
      | none=>simp[z6,hw]
      | some vr=>
       rcases vr with ⟨v,r0⟩;dsimp only;by_cases hc:v.1.1.1=L/\r0=r
       . rw[if_pos hc,mul_one];obtain ⟨c0,hf⟩:=h6 v (by omega);rw[<- h4 c0]
         refine sum_congr rfl λ z _=>congrArg _ ?_;cases z with
         | none=>simp[z6,hw,hc.1,hc.2]
         | some c=>
          simp only[z6,hw,show ¬ (v.1.1.1<L) by omega,↓reduceIte,hf];by_cases he:c=c0
          . subst he;simp
          . rw[if_pos (by simp[Ne.symm he]),if_pos (by simp[he])];dsimp only;rw[if_pos ⟨hc.1,congrArg Nat.succ hc.2⟩]
       . rw[if_neg hc,mul_zero];refine sum_eq_zero λ z _=>?_;cases z with
         | none=>simp only[z6,hw];split_ifs with h0<;>dsimp only<;>[rw[if_neg (λ h=>by have:=h.1;omega)];rw[if_neg (λ h=>hc ⟨h.1,Nat.succ.inj h.2⟩)]]<;>ring
         | some c=>
          simp only[z6,hw];split_ifs with h0 h3<;>dsimp only
          . rw[if_neg (λ h=>Nat.succ_ne_zero r h.2.symm)];ring
          . ring
          . rw[if_neg (λ h=>hc ⟨h.1,Nat.succ.inj h.2⟩)];ring
          . ring
     rw[qq P _ _ h7,ql,ihl r (by omega),show n+1 - (r+1) - 1=n - r - 1 by omega,show n+1 - (r+1) - L=n - r - L by omega,pow_succ];ring
lemma zd {k L n m_sum:ℕ} {β η p:ℝ} (hk:1<=k) (hL:2<=L) (hh:L+m_sum<=n) (h3:0<β) (h7:0<η) (h0:β*η<2) (ha:0<p) (h9:p<1) :
    let d:=2 - β*η;let g:EV k L:=es treeRoot 1;((1 - p)*β/2)*(1 - d/2)^(2*L)*(1 - 1/(k:ℝ))^(L - 1)*
      ∑ r∈Icc 0 m_sum,(Nat.choose (n - r - 1) (L - 1):ℝ)*p^L*(1 - p)^(n - r - L)*(1 - p/(k:ℝ))^r*(1 - d)^(2*r)<=
    iidExpect (a3Prob k p) (λ e:Fin n->OK k=>∑ z,a3Prob k p z*((1/2:ℝ)*⟪a3Hess β z (quadTraj (a3Hess β) η g 0 e),quadTraj (a3Hess β) η g 0 e⟫)):=by
 dsimp only;set d:=2 - β*η;let g:EV k L:=es treeRoot 1;let Q:=λ e:Fin n->OK k=>quadTraj (a3Hess β) η g 0 e;let P:=a3Prob k p;let C:=((1 - p)*β/2)*(1 - d/2)^(2*L);have he:∀ e,C*∑ r∈Icc 0 m_sum,(1 - d)^(2*r)*za (L:=L) r e<=∑ z,P z*((1/2:ℝ)*⟪a3Hess β z (Q e),Q e⟫):=λ e=>by
  have h8:∀ z,0<=P z*((1/2:ℝ)*⟪a3Hess β z (Q e),Q e⟫):=λ z=>
   mul_nonneg (z0 ha.le h9.le z) (mul_nonneg (by norm_num) (by cases z with | none=>exact ((theoremA3_tree_hessians_valid k L β h3).2 (Q e) (Q e)).2.1 | some c=>exact ((theoremA3_tree_hessians_valid k L β h3).1 c (Q e) (Q e)).2.1))
  have hb:=sum_nonneg λ z (_:z∈univ)=>h8 z;simp only[za];cases hw:z4 (L:=L) e with
  | none=>simp only[mul_zero,sum_const_zero];exact hb
  | some vr=>
   rcases vr with ⟨w,r0⟩;dsimp only;by_cases hc:w.1.1.1=L/\r0<=m_sum
   . rw[sum_eq_single r0 (λ b _ h=>by simp[Ne.symm h]) (λ h=>absurd (mem_Icc.mpr ⟨Nat.zero_le _,hc.2⟩) h)];simp only[hc.1,and_self,↓reduceIte,mul_one]
     have h6:0<=1 - d/2:=by dsimp only [d];linarith[mul_pos h3 h7]
     have hd:(1 - d/2)^(2*L)*(1 - d)^(2*r0)<=(Q e w)^2:=by
      have h1:=pl (mul_nonneg (pow_nonneg h6 L) (pow_nonneg (abs_nonneg _) r0)) ((zb h3 h7 h0 (by omega) e w r0 hw).2 hc.1) 2;rw[sq_abs] at h1;have:((1 - d/2)^L*|1 - d|^r0)^2=(1 - d/2)^(2*L)*(1 - d)^(2*r0):=by rw[mul_pow,<- pow_mul,mul_comm L 2,<- pow_mul,mul_comm r0 2,pow_mul |1 - d| 2 r0,sq_abs,<- pow_mul]
      linarith
     have hf:β*(Q e w)^2<=⟪treeH0 β (Q e),Q e⟫:=by
      rw[PiLp.inner_apply,show β*(Q e w)^2=⟪treeH0 β (Q e) w,Q e w⟫ by rw[RCLike.inner_apply,conj_trivial,qS,if_pos hc.1];ring];exact single_le_sum (f:=λ v=>⟪treeH0 β (Q e) v,Q e v⟫) (λ v _=>by dsimp only;rw[RCLike.inner_apply,conj_trivial,qS];split_ifs<;>[nlinarith only [mul_nonneg h3.le (mul_self_nonneg (Q e v))];simp]) (mem_univ w)
     have h4:(1 - p)*((1/2:ℝ)*⟪treeH0 β (Q e),Q e⟫)<=∑ z,P z*((1/2:ℝ)*⟪a3Hess β z (Q e),Q e⟫):=single_le_sum (f:=λ z=>P z*((1/2:ℝ)*⟪a3Hess β z (Q e),Q e⟫)) (λ z _=>h8 z) (mem_univ none);have hg:0<=1 - p:=(by linarith)
     calc C*(1 - d)^(2*r0)=((1 - p)*β/2)*((1 - d/2)^(2*L)*(1 - d)^(2*r0)):=by dsimp[C];ring
       _<=((1 - p)*β/2)*(Q e w)^2:=ml hd (by positivity)
       _=((1 - p)/2)*(β*(Q e w)^2):=(by ring)
       _<=((1 - p)/2)*⟪treeH0 β (Q e),Q e⟫:=ml hf (by positivity)
       _=(1 - p)*((1/2:ℝ)*⟪treeH0 β (Q e),Q e⟫):=(by ring)
       _<=_:=h4
   . rw[sum_eq_zero λ r hr=>by rw[if_neg (λ ⟨h1,h2⟩=>hc ⟨h1,h2 ▸ (mem_Icc.mp hr).2⟩),mul_zero],mul_zero];exact hb
 have h5:iidExpect P (λ e:Fin n->OK k=>C*∑ r∈Icc 0 m_sum,(1 - d)^(2*r)*za (L:=L) r e)=
     C*(1 - 1/(k:ℝ))^(L - 1)*∑ r∈Icc 0 m_sum,(Nat.choose (n - r - 1) (L - 1):ℝ)*p^L*(1 - p)^(n - r - L)*(1 - p/(k:ℝ))^r*(1 - d)^(2*r):=by
  unfold iidExpect;have h1:∀ e:Fin n->OK k,iidProb P e*(C*∑ r∈Icc 0 m_sum,(1 - d)^(2*r)*za (L:=L) r e)=∑ r∈Icc 0 m_sum,C*((1 - d)^(2*r)*(iidProb P e*za (L:=L) r e)):=λ e=>by rw[mul_sum,mul_sum];exact sum_congr rfl λ r _=>by ring
  simp_rw [h1];rw[sum_comm, mul_sum]; refine sum_congr rfl λ r hr=>?_; rw[← mul_sum,← mul_sum]; change C*((1 - d)^(2*r)*iidExpect P (za (L:=L) r))=_;rw[(zc (p:=p) hk hL n).2.2 r (by have:=(mem_Icc.mp hr).2;omega)];ring
 exact h5.symm.trans_le (qm (z0 ha.le h9.le) he)
lemma ze {d p B c_post:ℝ} {L k n r:ℕ} (h8:0<d) (hd:d<=1/16) (ho:16<=L) (hg:(L:ℝ)<=1/d) (hk:2*L<=k) (hh:r<=L) (hf:L<n - r) (hi:0<p) (he:p<=1/2) (hp:((L:ℝ) - ((n - r:ℕ):ℝ)*p)^2/(((n - r:ℕ):ℝ)*p*(1 - p))<=B) (hm:0<=c_post) (h5:c_post<=1 - (r:ℝ)*p/(k:ℝ)) : exp (-4:ℝ)*c_post*(exp (-(13/12:ℝ) - B)*(sqrt (L:ℝ)/(n:ℝ)))<= (1 - d/2)^(2*L)*(Nat.choose (n - r - 1) (L - 1):ℝ)*p^L*(1 - p)^(n - r - L)*(1 - p/(k:ℝ))^r*(1 - d)^(2*r):=by
 set s:=n - r;have h3:(0:ℝ)<s:=q0 (by omega);have h7:(0:ℝ)<L:=q0 (by omega);have h9:(0:ℝ)<((s - L:ℕ):ℝ):=q0 (by omega);have hj:(0:ℝ)<k:=q0 (by omega);have hc:exp (-4:ℝ)<=(1 - d/2)^(2*L)*(1 - d)^(2*r):=by
  rw[<- exp_log (mul_pos (pow_pos (by linarith:0<1 - d/2) _) (pow_pos (by linarith:0<1 - d) _)),log_mul (pow_pos (by linarith) _).ne' (pow_pos (by linarith) _).ne',log_pow,log_pow];apply exp_le_exp.mpr;have h1:=(mul_le_mul_of_nonpos_right (show ((2*L:ℕ):ℝ)<=2/d by push_cast;linarith[show 2*(1/d)=2/d by ring]) (by nlinarith:-(d/2) - (d/2)^2<=0)).trans (ml (qH (by linarith) (by linarith)) (q1 _));have h2:=(mul_le_mul_of_nonpos_right (show ((2*r:ℕ):ℝ)<=2/d by push_cast;linarith[q2 hh,show 2*(1/d)=2/d by ring]) (by nlinarith:-d - d^2<=0)).trans (ml (qH h8.le (by linarith)) (q1 _));have:(2/d)*(-(d/2) - (d/2)^2)=-1 - d/2:=(by field_simp);have:(2/d)*(-d - d^2)=-2 - 2*d:=(by field_simp);linarith
 have h6:c_post<=(1 - p/(k:ℝ))^r:=by
  have h:=one_add_mul_le_pow (by show -2 ≤ -(p/(k:ℝ)); rw[neg_le_neg_iff,div_le_iff₀ hj];linarith[show (32:ℝ)<=k by exact_mod_cast (show 32<=k by omega)] : -(p/(k:ℝ))>=-2) r;rw[show (1:ℝ)+(r:ℝ)*-(p/(k:ℝ))=1 - (r:ℝ)*p/(k:ℝ) by ring,show (1:ℝ)+-(p/(k:ℝ))=1 - p/(k:ℝ) by ring] at h;linarith
 have h4:(Nat.choose (s - 1) (L - 1):ℝ)=((L:ℝ)/(s:ℝ))*(Nat.choose s L:ℝ):=by
  have hn:∀ a b:ℕ,1<=b->b<=a->a*Nat.choose (a - 1) (b - 1)=b*Nat.choose a b:=λ a b hb hba=>by
   obtain ⟨a',rfl⟩:=Nat.exists_eq_add_of_le' (hb.trans hba);obtain ⟨b',rfl⟩:=Nat.exists_eq_add_of_le' hb;have:=Nat.succ_mul_choose_eq a' b';simp only[Nat.add_sub_cancel];linarith
  have:(s:ℝ)*(Nat.choose (s - 1) (L - 1):ℝ)=(L:ℝ)*(Nat.choose s L:ℝ):=by exact_mod_cast hn s L (by omega) hf.le
  rw[div_mul_eq_mul_div,eq_div_iff h3.ne'];linarith
 have h0:sqrt (L:ℝ)/(n:ℝ)<=((L:ℝ)/(s:ℝ))*sqrt ((s:ℝ)/((L:ℝ)*((s - L:ℕ):ℝ))):=by
  rw[show ((L:ℝ)/(s:ℝ))*sqrt ((s:ℝ)/((L:ℝ)*((s - L:ℕ):ℝ)))=sqrt ((L:ℝ)/((s:ℝ)*((s - L:ℕ):ℝ))) by rw[<- sqrt_sq (div_nonneg h7.le h3.le),<- sqrt_mul (by positivity)];congr 1;field_simp];have h1:sqrt (L:ℝ)/(s:ℝ)<=sqrt ((L:ℝ)/((s:ℝ)*((s - L:ℕ):ℝ))):=by
   conv_lhs=>rw[<- sqrt_sq h3.le,<- sqrt_div h7.le]
   exact sqrt_le_sqrt (dl h7.le (mul_pos h3 h9) (by nlinarith[q2 (Nat.sub_le s L)]))
  exact (dl (sqrt_nonneg _) h3 (q2 (Nat.sub_le n r))).trans h1
 have ha:exp (-(13/12:ℝ) - B)*(sqrt (L:ℝ)/(n:ℝ))<=(Nat.choose (s - 1) (L - 1):ℝ)*p^L*(1 - p)^(s - L):=by
  rw[h4];have h1:=ml (qK (s:=s) (L:=L) (p:=p) (by omega) hf hi (by linarith)) (div_nonneg h7.le h3.le);have h2:=mul_le_mul (exp_le_exp.mpr (by linarith:-(13/12:ℝ) - B<=-(13/12:ℝ) - ((L:ℝ) - (s:ℝ)*p)^2/((s:ℝ)*p*(1 - p)))) h0 (by positivity) (exp_pos _).le;linarith
 have hpk : 0 ≤ 1 - p/(k:ℝ) := by
  have hk32:(32:ℝ)<=k:=by exact_mod_cast (show 32<=k by omega)
  linarith[(div_le_iff₀ hj).2 (show p<=1*(k:ℝ) by linarith)]
 have hl:=mul_le_mul hc h6 hm (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _));linarith[mul_le_mul hl ha (by positivity) (mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)) (pow_nonneg hpk _))]
lemma zf {L k n m_sum:ℕ} {β η p B c_post c_pref:ℝ} (hh:0<β) (hg:0<η) (hc:0<2 - β*η) (h4:2 - β*η<=1/16) (hd:16<=L) (hb:(L:ℝ)<=1/(2 - β*η)) (hk:2*L<=k) (h8:m_sum<=L) (hl:L+m_sum<=n) (hf:0<p) (h7:p<=1/2) (h0:0<=c_post) (ha:0<=c_pref) (h5:c_pref<=(1 - p)*β/2) (hj:∀ r∈Icc 0 m_sum,L<n - r) (hi:∀ r∈Icc 0 m_sum,((L:ℝ) - ((n - r:ℕ):ℝ)*p)^2/(((n - r:ℕ):ℝ)*p*(1 - p))<=B) (h6:∀ r∈Icc 0 m_sum,c_post<=1 - (r:ℝ)*p/(k:ℝ)) :
    let b:ES (TV k L):=EuclideanSpace.single treeRoot 1;c_pref*exp (-(1/2:ℝ))*exp (-4:ℝ)*c_post*exp (-(13/12:ℝ) - B)*(((m_sum+1:ℕ):ℝ)*(sqrt (L:ℝ)/(n:ℝ)))<=
    iidExpect (a3Prob k p) (λ w:Fin n->OK k=>∑ z:OK k,a3Prob k p z*((1/2:ℝ)*⟪a3Hess β z (quadTraj (a3Hess β) η b 0 w),quadTraj (a3Hess β) η b 0 w⟫)):=by
 dsimp only;set d:=2 - β*η;have h1:((m_sum+1:ℕ):ℝ)*(exp (-4:ℝ)*c_post*(exp (-(13/12:ℝ) - B)*(sqrt (L:ℝ)/(n:ℝ))))<=
     (1 - d/2)^(2*L)*∑ r∈Icc 0 m_sum,(Nat.choose (n - r - 1) (L - 1):ℝ)*p^L*(1 - p)^(n - r - L)*(1 - p/(k:ℝ))^r*(1 - d)^(2*r):=by
  rw[mul_sum]
  calc _=∑ _r∈Icc 0 m_sum,exp (-4:ℝ)*c_post*(exp (-(13/12:ℝ) - B)*(sqrt (L:ℝ)/(n:ℝ))):=by rw[sum_const,Nat.card_Icc,Nat.sub_zero,nsmul_eq_mul]
    _<=_:=sum_le_sum λ r hr=>by linarith[ze hc h4 hd hb hk ((mem_Icc.mp hr).2.trans h8) (hj r hr) hf h7 (hi r hr) h0 (h6 r hr)]
 have h3:=mul_le_mul h5 (qY (by omega) hk) (exp_pos _).le (by linarith);have he:0<=1 - 1/(k:ℝ):=by linarith[one_div_le_one_div_of_le (by norm_num:(0:ℝ)<32) (show (32:ℝ)<=k by exact_mod_cast (show 32<=k by omega))]
 have hm:0<=1 - p:=(by linarith);have h2:=mul_le_mul h3 h1 (by positivity) (mul_nonneg (by positivity) (pow_nonneg he _));have h9:=zd (k:=k) (L:=L) (n:=n) (m_sum:=m_sum) (β:=β) (η:=η) (p:=p) (by omega) (by omega) hl hh hg (by linarith) hf (by linarith)
 calc _=(c_pref*exp (-(1/2:ℝ)))*(((m_sum+1:ℕ):ℝ)*(exp (-4:ℝ)*c_post*(exp (-(13/12:ℝ) - B)*(sqrt (L:ℝ)/(n:ℝ))))):=(by ring)
   _<=_:=h2
   _=((1 - p)*β/2)*(1 - d/2)^(2*L)*(1 - 1/(k:ℝ))^(L - 1)*∑ r∈Icc 0 m_sum,(Nat.choose (n - r - 1) (L - 1):ℝ)*p^L*(1 - p)^(n - r - L)*(1 - p/(k:ℝ))^r*(1 - d)^(2*r):=(by ring)
   _<=_:=h9
lemma zg {L n r:ℕ} {p B:ℝ} (hL:1<=L) (h4:r<n) (h8:(r:ℝ)<=(n:ℝ)/4) (h0:p=(L:ℝ)/(n:ℝ)) (h6:0<p) (h9:p<1) (h2:p^2*(r:ℝ)^2<=B*((3/4:ℝ)*(L:ℝ)*(1 - p))) : ((L:ℝ) - ((n - r:ℕ):ℝ)*p)^2/(((n - r:ℕ):ℝ)*p*(1 - p))<=B:=by
 have ha:(0:ℝ)<n:=q0 (by omega);have h7:(0:ℝ)<((n - r:ℕ):ℝ):=q0 (by omega);have h3:0<1 - p:=(by linarith);have h5:(L:ℝ) - ((n - r:ℕ):ℝ)*p=p*(r:ℝ):=by rw[q3 h4.le,h0];field_simp;ring
 rw[h5,mul_pow,div_le_iff₀ (by positivity)];have h1:(3/4:ℝ)*(L:ℝ)<=((n - r:ℕ):ℝ)*p:=by
  have:=mr (show (3/4:ℝ)*n<=((n - r:ℕ):ℝ) by rw[q3 h4.le];linarith) h6.le
  have:(n:ℝ)*p=L:=by rw[h0];field_simp
  linarith
 have hb:0<=B:=nonneg_of_mul_nonneg_left ((by positivity:(0:ℝ)<=p^2*(r:ℝ)^2).trans h2) (by have:(0:ℝ)<L:=q0 (by omega);positivity);nlinarith[mr h1 h3.le]
def theoremA3_part2_supercommuting_risk_stmt : Prop :=
  ∀ (β η : ℝ) (T : ℕ), 0 < β → 0 < η → 2 - β * η ∈ Set.Ioc (0 : ℝ) (1 / 16) →
    let δ := 2 - β * η; let L := Nat.floor (1 / δ); let k := Nat.ceil (2 / δ)
    1 + Nat.ceil ((L : ℝ) / sqrt δ) ≤ T →
    let p := (L : ℝ) / ((T - 1 : ℕ) : ℝ)
    let x₁ : EuclideanSpace ℝ (TreeVertex k L) := EuclideanSpace.single treeRoot 1
    (∀ z, 0 ≤ a3Prob k p z) ∧ ∑ z : Option (Fin k), a3Prob k p z = 1 ∧ ‖x₁‖ = 1 ∧
    (exp (-9) / (8 * sqrt (2 * Real.pi))) * (‖x₁‖ ^ 2 / (η * (δ * sqrt δ) * (T : ℝ))) ≤
    iidExpect (a3Prob k p) (fun ω : Fin (T - 1) → Option (Fin k) =>
      ∑ z : Option (Fin k), a3Prob k p z * ((1 / 2 : ℝ) * ⟪a3Hess β z (quadTraj (a3Hess β) η x₁ 0 ω), quadTraj (a3Hess β) η x₁ 0 ω⟫))
lemma zh:exp (-9:ℝ)/(8*sqrt (2*Real.pi))<=(3/8:ℝ)*exp (-(1/2:ℝ))*exp (-4:ℝ)*(7/8:ℝ)*exp (-(13/12:ℝ) - 2)*(3/4:ℝ):=by
 have h3:(1:ℝ)<=sqrt (2*Real.pi):=by rw[<- sqrt_one];exact sqrt_le_sqrt (by linarith[Real.two_le_pi])
 have h1:exp (-9:ℝ)/(8*sqrt (2*Real.pi))<=exp (-9:ℝ)/8:=dl (exp_pos _).le (by norm_num) (by nlinarith);have h2:exp (-(1/2:ℝ))*exp (-4:ℝ)*exp (-(13/12:ℝ) - 2)=exp (-(91/12:ℝ)):=by rw[<- exp_add,<- exp_add];congr 1;norm_num
 have h0:(8/3:ℝ)*exp (-9:ℝ)<=exp (-(91/12:ℝ)):=by
  have:exp (-9:ℝ)*exp 1<=exp (-(91/12:ℝ)):=by rw[<- exp_add];exact exp_le_exp.mpr (by norm_num)
  linarith[mr qd.le (exp_pos (-9:ℝ)).le]
 rw[show (3/8:ℝ)*exp (-(1/2:ℝ))*exp (-4:ℝ)*(7/8:ℝ)*exp (-(13/12:ℝ) - 2)*(3/4:ℝ)=((3/8:ℝ)*(7/8:ℝ)*(3/4:ℝ))*exp (-(91/12:ℝ)) by rw[<- h2];ring];linarith[ml h0 (by norm_num:(0:ℝ)<=(3/8)*(7/8)*(3/4)),exp_pos (-9:ℝ)]
set_option maxHeartbeats 600000 in
lemma zi {L k n T:ℕ} {β η p:ℝ} (ho:0<β) (hk:0<η) (h2:0<2 - β*η) (h7:2 - β*η<=1/16) (hj:16<=L) (h5:(L:ℝ)<=1/(2 - β*η)) (hn:1/(2 - β*η) - 1<(L:ℝ)) (hz:1/(2 - β*η)<=((L+1:ℕ):ℝ)) (hh:2/(2 - β*η)<=(k:ℝ)) (hb:(L:ℝ)/sqrt (2 - β*η)<=(n:ℝ)) (hc:(n:ℝ)<=T) (h4:p=(L:ℝ)/(n:ℝ)) :
    let d:=2 - β*η;let b:ES (TV k L):=EuclideanSpace.single treeRoot 1;(∀ z,0<=a3Prob k p z)/\∑ z:OK k,a3Prob k p z=1/\‖b‖=1/\ (exp (-9)/(8*sqrt (2*Real.pi)))*(‖b‖^2/(η*(d*sqrt d)*(T:ℝ)))<=
    iidExpect (a3Prob k p) (λ w:Fin n->OK k=>∑ z:OK k,a3Prob k p z*((1/2:ℝ)*⟪a3Hess β z (quadTraj (a3Hess β) η b 0 w),quadTraj (a3Hess β) η b 0 w⟫)):=by
 dsimp only;set d:=2 - β*η;have h0:0<sqrt d:=sqrt_pos.mpr h2;have h6:sqrt d<=1/4:=by linarith[sqrt_le_sqrt h7,show sqrt (1/16:ℝ)=1/4 by rw[show (1/16:ℝ)=(1/4)^2 by norm_num,sqrt_sq (by norm_num)]]
 have hx:(0:ℝ)<L:=q0 (by omega);have hd:2*L<=k:=by exact_mod_cast (show (2*L:ℝ)<=k by linarith[show 2*(1/d)=2/d by ring])
 have hm:4*L<=n:=by exact_mod_cast ((show (4*L:ℝ)<=(L:ℝ)/sqrt d by rw[le_div_iff₀ h0];nlinarith).trans hb)
 have hf:(0:ℝ)<n:=q0 (by omega);have hA:(0:ℝ)<T:=lt_of_lt_of_le hf hc;have ha:0<p:=h4 ▸ div_pos hx hf;have h3:p<=sqrt d:=by rw[h4,div_le_iff₀ hf];rw[div_le_iff₀ h0] at hb;linarith
 have ht:p<=1/4:=h3.trans h6;have hl:‖(EuclideanSpace.single treeRoot 1:ES (TV k L))‖=1:=by simp
 refine ⟨z0 ha.le (by linarith),z1 (by omega) p,hl,?_⟩;rw[hl,one_pow]
 have hg:1/η<=β:=by rw[div_le_iff₀ hk];linarith
 have hy:(15/16:ℝ)/d<=(L:ℝ):=by
  have:1/d - 1=(1 - d)/d:=(by field_simp)
  linarith[dr (show (15/16:ℝ)<=1 - d by linarith) h2.le]
 have h8:(3/4:ℝ)/sqrt d<=sqrt (L:ℝ):=by
  calc (3/4:ℝ)/sqrt d=sqrt ((9/16:ℝ)/d):=by rw[sqrt_div (by norm_num),show (9/16:ℝ)=(3/4)^2 by norm_num,sqrt_sq (by norm_num)]
    _<=sqrt (L:ℝ):=sqrt_le_sqrt ((dr (by norm_num : (9/16:ℝ) ≤ 15/16) h2.le).trans hy)
 have he:(3/4:ℝ)/(d*sqrt d*(T:ℝ))<=((L+1:ℕ):ℝ)*(sqrt (L:ℝ)/(n:ℝ)):=by
  have h1:=div_le_div₀ (by positivity) (mul_le_mul hz h8 (by positivity) (by positivity)) hf hc;have:((1/d)*((3/4:ℝ)/sqrt d))/(T:ℝ)=(3/4:ℝ)/(d*sqrt d*(T:ℝ)):=(by field_simp);have:(((L+1:ℕ):ℝ)*sqrt (L:ℝ))/(n:ℝ)=((L+1:ℕ):ℝ)*(sqrt (L:ℝ)/(n:ℝ)):=(by ring);linarith
 have hw:∀ r∈Icc 0 L,((L:ℝ) - ((n - r:ℕ):ℝ)*p)^2/(((n - r:ℕ):ℝ)*p*(1 - p))<=2:=λ r hr=>by
  have hp:=(mem_Icc.mp hr).2;refine zg (by omega) (by omega) (by have:(4*r:ℝ)<=n:=(by exact_mod_cast (show 4*r<=n by omega));linarith) h4 ha (by linarith) ?_;have hu:p^2<=d:=by have:=pl ha.le h3 2;rwa [sq_sqrt h2.le] at this
  have hq:(r:ℝ)^2<=(1/d)^2:=pl (q1 r) ((q2 hp).trans h5) 2;have hv:p^2*(r:ℝ)^2<=1/d:=by
   have:=mul_le_mul hu hq (sq_nonneg _) h2.le
   have:d*(1/d)^2=1/d:=(by field_simp)
   linarith
  have:(9/8:ℝ)*(L:ℝ)<=2*((3/4:ℝ)*(L:ℝ)*(1 - p)):=(by nlinarith)
  have hmid : 1/d ≤ (9/8:ℝ)*(L:ℝ) := by
   rw [div_le_iff₀ h2] at hy ⊢
   linarith only [hy]
  exact hv.trans (hmid.trans this)
 have h9:∀ r∈Icc 0 L,(7/8:ℝ)<=1 - (r:ℝ)*p/(k:ℝ):=λ r hr=>by
  have h1:=div_le_div₀ (by positivity) (mul_le_mul ((q2 (mem_Icc.mp hr).2).trans h5) h3 ha.le (by positivity)) (by positivity) hh;have:((1/d)*sqrt d)/(2/d)=sqrt d/2:=(by field_simp);linarith
 have hi:=zf (L:=L) (k:=k) (n:=n) (m_sum:=L) (β:=β) (η:=η) (p:=p) (B:=2) (c_post:=7/8) (c_pref:=(3/8:ℝ)*(1/η))
  ho hk h2 h7 hj h5 hd le_rfl (by omega) ha (by linarith) (by norm_num) (by positivity) (by nlinarith) (λ r hr=>by have:=(mem_Icc.mp hr).2;omega) hw h9
 calc _<=_:=mr zh (by positivity:0<=1/(η*(d*sqrt d)*(T:ℝ)))
   _=((3/8:ℝ)*(1/η)*exp (-(1/2:ℝ))*exp (-4:ℝ)*(7/8:ℝ)*exp (-(13/12:ℝ) - 2))*((3/4:ℝ)/(d*sqrt d*(T:ℝ))):=(by ring_nf)
   _<=_:=ml he (by positivity)
   _<=_:=hi
theorem theoremA3_part2_supercommuting_risk : theoremA3_part2_supercommuting_risk_stmt := by
 intro b e T h4 h3 h0;dsimp only;intro hT;have h2:0<2 - b*e:=h0.1;have h1:2 - b*e<=1/16:=h0.2;exact zi h4 h3 h2 h1 (Nat.le_floor (by rw[le_div_iff₀ h2];push_cast;linarith)) (Nat.floor_le (by positivity))
  (by linarith[Nat.lt_floor_add_one (1/(2 - b*e))]) (by push_cast;exact (Nat.lt_floor_add_one _).le) (Nat.le_ceil _)
  ((Nat.le_ceil _).trans (q2 (show Nat.ceil ((Nat.floor (1/(2 - b*e)):ℝ)/sqrt (2 - b*e))<=T - 1 by omega))) (q2 (Nat.sub_le T 1)) rfl
def theoremA3_part2_plateau_stmt : Prop :=
  ∀ (β η : ℝ) (T : ℕ), 0 < β → 0 < η → 2 - β * η ∈ Set.Ioc (0 : ℝ) (1 / 16) →
    let δ := 2 - β * η; let L := Nat.floor (1 / δ); let k := Nat.ceil (2 / δ)
    (1 ≤ T → T ≤ 2 * L → ∀ x₁ : ℝ, (β / 2) * exp (-5) * x₁ ^ 2 ≤ (β / 2) * (1 - δ) ^ (2 * (T - 1)) * x₁ ^ 2) ∧
    (2 * L + 1 ≤ T → T < 1 + Nat.ceil ((L : ℝ) / sqrt δ) →
      let p := (L : ℝ) / ((T - 1 : ℕ) : ℝ)
      let x₁ : EuclideanSpace ℝ (TreeVertex k L) := EuclideanSpace.single treeRoot 1
      (∀ z, 0 ≤ a3Prob k p z) ∧ ∑ z : Option (Fin k), a3Prob k p z = 1 ∧ ‖x₁‖ = 1 ∧
      (exp (-9) / 8) * β * ‖x₁‖ ^ 2 ≤
      iidExpect (a3Prob k p) (fun ω : Fin (T - 1) → Option (Fin k) =>
        ∑ z : Option (Fin k), a3Prob k p z * ((1 / 2 : ℝ) * ⟪a3Hess β z (quadTraj (a3Hess β) η x₁ 0 ω), quadTraj (a3Hess β) η x₁ 0 ω⟫)))
set_option maxHeartbeats 600000 in
lemma zj {L k n w:ℕ} {β η p:ℝ} (hm:0<β) (hp:0<η) (hi:0<2 - β*η) (ha:2 - β*η<=1/16) (hh:16<=L) (hg:(L:ℝ)<=1/(2 - β*η)) (h7:2*L<=k) (h6:2*L<=n) (h0:p=(L:ℝ)/(n:ℝ)) (h3:(w:ℝ)<=sqrt (L:ℝ)/p) (hb:sqrt (L:ℝ)/p<((w+1:ℕ):ℝ)) (hc:w<=L) :
    let c:ES (TV k L):=EuclideanSpace.single treeRoot 1;(∀ z,0<=a3Prob k p z)/\∑ z:OK k,a3Prob k p z=1/\‖c‖=1/\ (exp (-9)/8)*β*‖c‖^2<=
    iidExpect (a3Prob k p) (λ b:Fin n->OK k=>∑ z:OK k,a3Prob k p z*((1/2:ℝ)*⟪a3Hess β z (quadTraj (a3Hess β) η c 0 b),quadTraj (a3Hess β) η c 0 b⟫)):=by
 dsimp only;set d:=2 - β*η;have hf:(0:ℝ)<L:=q0 (by omega);have hk:(0:ℝ)<n:=q0 (by omega);have h9:0<p:=h0 ▸ div_pos hf hk;have h5:p<=1/2:=by
  rw[h0,div_le_iff₀ hk];have:(2*L:ℝ)<=n:=by exact_mod_cast h6
  linarith
 have hn:‖(EuclideanSpace.single treeRoot 1:ES (TV k L))‖=1:=by simp
 refine ⟨z0 h9.le (by linarith),z1 (by omega) p,hn,?_⟩;rw[hn,one_pow,mul_one]
 have hj:(4:ℝ)<=sqrt (L:ℝ):=by rw[show (4:ℝ)=sqrt 16 by rw[show (16:ℝ)=4^2 by norm_num,sqrt_sq (by norm_num)]];exact sqrt_le_sqrt (by exact_mod_cast hh)
 have hu:sqrt (L:ℝ)/p=(n:ℝ)/sqrt (L:ℝ):=by rw[h0];field_simp;exact sq_sqrt hf.le
 have h4:∀ r ≤ w,(r:ℝ)<=(n:ℝ)/4:=λ r hr=>by linarith[(q2 hr).trans h3,dl hk.le (by norm_num) hj]
 have hq:(1:ℝ)<=((w+1:ℕ):ℝ)*(sqrt (L:ℝ)/(n:ℝ)):=by
  have:(sqrt (L:ℝ)/p)*(sqrt (L:ℝ)/(n:ℝ))=1:=by rw[h0,div_mul_div_comm,mul_self_sqrt hf.le];field_simp
  linarith[mr hb.le (by positivity:0<=sqrt (L:ℝ)/(n:ℝ))]
 have h8:exp (-9:ℝ)/8<=(1/4:ℝ)*exp (-(1/2:ℝ))*exp (-4:ℝ)*(3/4:ℝ)*exp (-(13/12:ℝ) - 8/3):=by
  have he:exp (-(1/2:ℝ))*exp (-4:ℝ)*exp (-(13/12:ℝ) - 8/3)=exp (-(33/4:ℝ)):=by rw[<- exp_add,<- exp_add];congr 1;norm_num
  rw[show (1/4:ℝ)*exp (-(1/2:ℝ))*exp (-4:ℝ)*(3/4:ℝ)*exp (-(13/12:ℝ) - 8/3)=(3/16:ℝ)*exp (-(33/4:ℝ)) by rw[<- he];ring];linarith[exp_le_exp.mpr (show (-9:ℝ)<=-(33/4:ℝ) by norm_num),exp_pos (-9:ℝ)]
 have h2:∀ r∈Icc 0 w,L<n - r:=λ r hr=>by
  have h1:=h4 r (mem_Icc.mp hr).2;have:(2*L:ℝ)<=n:=by exact_mod_cast h6
  have:r+L<n:=by exact_mod_cast (show ((r+L:ℕ):ℝ)<n by push_cast;linarith)
  omega
 have hw:∀ r∈Icc 0 w,((L:ℝ) - ((n - r:ℕ):ℝ)*p)^2/(((n - r:ℕ):ℝ)*p*(1 - p))<=8/3:=λ r hr=>by
  have ho:=(mem_Icc.mp hr).2;have hx:=h2 r hr;refine zg (by omega) (by omega) (h4 r ho) h0 h9 (by linarith) ?_;have h':=(le_div_iff₀ h9).mp ((q2 ho).trans h3);have hs:=pl (mul_nonneg h9.le (q1 r)) (by linarith:p*(r:ℝ)<=sqrt (L:ℝ)) 2;rw[mul_pow,sq_sqrt hf.le] at hs;nlinarith
 have hd:∀ r∈Icc 0 w,(3/4:ℝ)<=1 - (r:ℝ)*p/(k:ℝ):=λ r hr=>by
  have hv:(0:ℝ)<k:=q0 (by omega);have ht:(r:ℝ)*p/(k:ℝ)<=1/4:=by
   rw[div_le_iff₀ hv];have:=mul_le_mul (q2 ((mem_Icc.mp hr).2.trans hc)) h5 h9.le hf.le;have:(2*(L:ℝ))<=k:=by exact_mod_cast h7
   linarith
  linarith
 have hl:=zf (L:=L) (k:=k) (n:=n) (m_sum:=w) (β:=β) (η:=η) (p:=p) (B:=8/3) (c_post:=3/4) (c_pref:=(1/4:ℝ)*β)
  hm hp hi ha hh hg h7 hc (by omega) h9 h5 (by norm_num) (by positivity) (by nlinarith) h2 hw hd
 calc _<=_:=mr h8 hm.le
   _=(1/4:ℝ)*β*exp (-(1/2:ℝ))*exp (-4:ℝ)*(3/4:ℝ)*exp (-(13/12:ℝ) - 8/3):=(by ring)
   _<=_:=le_mul_of_one_le_right (by positivity) hq
   _<=_:=hl
theorem theoremA3_part2_plateau : theoremA3_part2_plateau_stmt := by
 intro b e T hf hd h0;dsimp only;set d:=2 - b*e;have h3:0<d:=h0.1;have h6:d<=1/16:=h0.2;have ha:16<=Nat.floor (1/d):=Nat.le_floor (by rw[le_div_iff₀ h3];push_cast;linarith);have h4:(Nat.floor (1/d):ℝ)<=1/d:=Nat.floor_le (by positivity);have h8:2*Nat.floor (1/d)<=Nat.ceil (2/d):=by
  have:2/d<=(Nat.ceil (2/d):ℝ):=Nat.le_ceil (2/d)
  exact_mod_cast (show (2*Nat.floor (1/d):ℝ)<=Nat.ceil (2/d) by linarith[show 2*(1/d)=2/d by ring])
 constructor
 . intro hk hj c
   have he:exp (-5:ℝ)<=(1 - d)^(2*(T - 1)):=by
    rw[<- exp_log (pow_pos (by linarith:0<1 - d) _),log_pow];apply exp_le_exp.mpr;have hi:((2*(T - 1):ℕ):ℝ)<=4/d:=by
     have:((2*(T - 1):ℕ):ℝ)<=4*(Nat.floor (1/d):ℝ):=by exact_mod_cast (show 2*(T - 1)<=4*Nat.floor (1/d) by omega)
     linarith[show 4*(1/d)=4/d by ring]
    have h1:=(mul_le_mul_of_nonpos_right hi (by nlinarith:-d - d^2<=0)).trans (ml (qH h3.le (by linarith)) (q1 _));have:(4/d)*(-d - d^2)=-4 - 4*d:=(by field_simp);linarith
   linarith[mr (ml he (by positivity:0<=b/2)) (sq_nonneg c)]
 . intro hb hc
   have hl:(0:ℝ)<(Nat.floor (1/d):ℝ):=q0 (by omega);have hh:(0:ℝ)<((T - 1:ℕ):ℝ):=q0 (by omega);have h7:((T - 1:ℕ):ℝ)<(Nat.floor (1/d):ℝ)/sqrt d:=Nat.lt_ceil.mp (show T - 1<Nat.ceil ((Nat.floor (1/d):ℝ)/sqrt d) by omega);have h5:sqrt d<(Nat.floor (1/d):ℝ)/((T - 1:ℕ):ℝ):=by rw[lt_div_iff₀ hh];rw[lt_div_iff₀ (sqrt_pos.mpr h3)] at h7;linarith
   have h9:Nat.floor (sqrt (Nat.floor (1/d):ℝ)/((Nat.floor (1/d):ℝ)/((T - 1:ℕ):ℝ)))<=Nat.floor (1/d):=by
    apply Nat.floor_mono
    have hg:sqrt (Nat.floor (1/d):ℝ)<=1/sqrt d:=by rw[show 1/sqrt d=sqrt (1/d) by rw[sqrt_div zero_le_one,sqrt_one]];exact sqrt_le_sqrt h4
    have h2:=div_le_div₀ (by positivity) hg (sqrt_pos.mpr h3) h5.le;have:(1/sqrt d)/sqrt d=1/d:=by rw[div_div,mul_self_sqrt h3.le]
    linarith
   exact zj hf hd h3 h6 ha h4 h8 (by omega) rfl (Nat.floor_le (by positivity)) (by push_cast;exact Nat.lt_floor_add_one _) h9
noncomputable def halfSpaceLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (β : ℝ) (a x : E) : ℝ := (β / 2) * (max 0 ⟪a, x⟫) ^ 2
def halfSpaceGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (β : ℝ) (a x : E) : E := (β * max 0 ⟪a, x⟫) • a

lemma zk (u:ℝ):HasDerivAt (λ t:ℝ=>(max (0:ℝ) t)^2) (2*max (0:ℝ) u) u:=by
 rcases lt_trichotomy u 0 with hu | rfl | hu
 . rw[show 2*max (0:ℝ) u=0 by simp[max_eq_left hu.le]]
   exact (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq (by filter_upwards [Iio_mem_nhds hu] with t (ht:t<0);simp[max_eq_left ht.le])
 . rw[hasDerivAt_iff_tendsto_slope_zero];simp only[max_self,mul_zero,zero_pow (by norm_num:2≠0),sub_zero,zero_add]
   refine squeeze_zero_norm (λ t=>?_) (by simpa using (continuous_norm.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds)
   rw[smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_inv,abs_pow,abs_of_nonneg (le_max_left 0 t)];by_cases ht:t=0
   . simp[ht]
   . exact (ml (pl (le_max_left 0 t) (max_le (abs_nonneg t) (le_abs_self t)) 2) (inv_nonneg.mpr (abs_pos.mpr ht).le)).trans_eq (by have:=(abs_pos.mpr ht).ne';field_simp)
 . rw[show 2*max (0:ℝ) u=2*u by simp[max_eq_right hu.le]]
   exact (by simpa using hasDerivAt_pow 2 u:HasDerivAt (λ t:ℝ=>t^2) (2*u) u).congr_of_eventuallyEq (by filter_upwards [Ioi_mem_nhds hu] with t (ht:0<t);simp[max_eq_right ht.le])
lemma zl {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (β : ℝ) (a x:E) : HasFDerivAt (halfSpaceLoss β a) (innerSL ℝ (halfSpaceGrad β a x)) x:=by
 have hc:=(by convert (zk ⟪a,x⟫).const_mul (β/2) using 1;ring :
  HasDerivAt (λ t:ℝ=>(β/2)*(max (0:ℝ) t)^2) (β*max (0:ℝ) ⟪a,x⟫) ⟪a,x⟫).comp_hasFDerivAt x (innerSL ℝ a).hasFDerivAt
 rwa [show (β*max (0:ℝ) ⟪a,x⟫)•innerSL ℝ a=innerSL ℝ (halfSpaceGrad β a x) by ext y;simp[ContinuousLinearMap.smul_apply,innerSL_apply,halfSpaceGrad]] at hc
lemma zm {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β : ℝ} (h1:0<=β) {a:E} (ha:‖a‖=1) (x y:E) : ‖halfSpaceGrad β a y - halfSpaceGrad β a x‖<=β*‖y - x‖:=by
 unfold halfSpaceGrad;rw[<- sub_smul,norm_smul,ha,mul_one,<- mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg h1];have h0:|max (0:ℝ) ⟪a,y⟫ - max (0:ℝ) ⟪a,x⟫|<=|⟪a,y⟫ - ⟪a,x⟫|:=by
  rcases le_total 0 ⟪a,y⟫ with hy | hy<;>rcases le_total 0 ⟪a,x⟫ with hx | hx
  . simp[max_eq_right hy,max_eq_right hx]
  . simp only[max_eq_right hy,max_eq_left hx,sub_zero,abs_of_nonneg hy,abs_of_nonneg (show 0<=⟪a,y⟫ - ⟪a,x⟫ by linarith)];linarith
  . simp only[max_eq_left hy,max_eq_right hx,zero_sub,abs_neg,abs_of_nonneg hx,abs_of_nonpos (show ⟪a,y⟫ - ⟪a,x⟫<=0 by linarith)];linarith
  . simp[max_eq_left hy,max_eq_left hx]
 exact ml (h0.trans (by rw[<- inner_sub_right];simpa [ha] using abs_real_inner_le_norm a (y - x))) h1
lemma zn {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {β : ℝ} (h0:0<=β) (a x y:E) : halfSpaceLoss β a x+⟪halfSpaceGrad β a x,y - x⟫<=halfSpaceLoss β a y:=by
 unfold halfSpaceLoss halfSpaceGrad;rw[real_inner_smul_left,inner_sub_right];set s:=⟪a,x⟫;set t:=⟪a,y⟫;rcases le_or_gt s 0 with hs | hs
 . simp only[max_eq_left hs,zero_pow (by norm_num:2≠0),mul_zero,zero_mul,add_zero];positivity
 . rw[max_eq_right hs.le];linarith[ml (show s^2+2*s*(t - s)<=(max 0 t)^2 by nlinarith[sq_nonneg (max 0 t - s),le_max_right (0:ℝ) t]) (by positivity:0<=β/2)]
lemma zo {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (β : ℝ) (a:E):halfSpaceLoss β a 0=0/\halfSpaceGrad β a 0=0:=by simp[halfSpaceLoss,halfSpaceGrad]
def sgdTraj {Ω E : Type*} [AddCommGroup E] [Module ℝ E] (g : Ω → E → E) (η : ℝ) (x₁ : E) : ∀ {n : ℕ}, (Fin n → Ω) → E
  | 0, _ => x₁
  | _ + 1, ω => let prev := sgdTraj g η x₁ (Fin.init ω); prev - η • g (ω (Fin.last _)) prev

noncomputable def a4Normal (θ : ℝ) (b : Bool) : E2 := match b with | false => es (0 : Fin 2) (cos θ) + es (1 : Fin 2) (sin θ) | true => es (0 : Fin 2) (-cos θ) + es (1 : Fin 2) (sin θ)
noncomputable def a4Init (θ : ℝ) : E2 := es (1 : Fin 2) (1 / sin θ)

lemma zp (q:ℝ) (b:Bool):‖a4Normal q b‖=1:=by
 have:‖a4Normal q b‖^2=1:=by rw[EuclideanSpace.norm_sq_eq,Fin.sum_univ_two];cases b<;>simp[a4Normal,es,EuclideanSpace.single_apply,cos_sq_add_sin_sq]
 nlinarith[norm_nonneg (a4Normal q b)]
def theoremA4_halfspace_properties_stmt : Prop :=
  ∀ (β θ : ℝ), 0 < β → 0 < θ → θ < Real.pi / 4 →
    (∀ b : Bool, ‖a4Normal θ b‖ = 1) ∧
    (∀ b x, HasFDerivAt (halfSpaceLoss β (a4Normal θ b)) (innerSL ℝ (halfSpaceGrad β (a4Normal θ b) x)) x) ∧
    (∀ b x y, ‖halfSpaceGrad β (a4Normal θ b) y - halfSpaceGrad β (a4Normal θ b) x‖ ≤ β * ‖y - x‖) ∧
    (∀ b x y, halfSpaceLoss β (a4Normal θ b) x + ⟪halfSpaceGrad β (a4Normal θ b) x, y - x⟫ ≤ halfSpaceLoss β (a4Normal θ b) y) ∧
    (∀ b, halfSpaceLoss β (a4Normal θ b) 0 = 0 ∧ halfSpaceGrad β (a4Normal θ b) 0 = 0) ∧
    (1 / 2 : ℝ) * (halfSpaceLoss β (a4Normal θ false) (a4Init θ) + halfSpaceLoss β (a4Normal θ true) (a4Init θ)) = β / 2
theorem theoremA4_halfspace_properties : theoremA4_halfspace_properties_stmt := by
 intro c q h3 h0 h2;have h4:0<sin q:=sin_pos_of_pos_of_lt_pi h0 (by linarith[Real.pi_pos]);refine ⟨zp q,λ b x=>zl c _ x,λ b x y=>zm h3.le (zp q b) x y,λ b x y=>zn h3.le _ x y,λ b=>zo c _,?_⟩;have h1:∀ b:Bool,⟪a4Normal q b,a4Init q⟫=1:=λ b=>by rw[PiLp.inner_apply,Fin.sum_univ_two];cases b<;>simp[a4Normal,a4Init,es,EuclideanSpace.single_apply]<;>field_simp
 simp only[halfSpaceLoss,h1];norm_num;ring
def a4Step1D (δ y : ℝ) (b : Bool) : ℝ := if b = false then y - (2 - δ) * max 0 (y + 1) else y + (2 - δ) * max 0 (-y + 1)
def a4Limit1D (δ : ℝ) : ∀ {h : ℕ}, (Fin h → Bool) → ℝ | 0, _ => 0 | _ + 1, ω => a4Step1D δ (a4Limit1D δ (Fin.init ω)) (ω (Fin.last _))

lemma zq {d y:ℝ} (h3:0<d) (h2:d<=1/2) (hy:1<=|y|) (b:Bool):1<=|a4Step1D d y b|:=by
 unfold a4Step1D;rcases le_or_gt 1 y with h1 | h1
 . cases b<;>simp only[↓reduceIte,Bool.true_eq_false]
   . rw[max_eq_right (by linarith),show y - (2 - d)*(y+1)=-((1 - d)*y+(2 - d)) by ring,abs_neg,abs_of_pos (by nlinarith)];nlinarith
   . rw[max_eq_left (by linarith),mul_zero,add_zero,abs_of_pos (by linarith)];exact h1
 . have h4:y<=-1:=by rcases le_or_gt 0 y with h0 | h0<;>[rw[abs_of_nonneg h0] at hy;rw[abs_of_neg h0] at hy]<;>linarith
   cases b<;>simp only[↓reduceIte,Bool.true_eq_false]
   . rw[max_eq_left (by linarith),mul_zero,sub_zero,abs_of_neg (by linarith)];linarith
   . rw[max_eq_right (by linarith),show y+(2 - d)*(-y+1)=(1 - d)*(-y)+(2 - d) by ring,abs_of_pos (by nlinarith)];nlinarith
lemma zr {d y:ℝ} (h3:0<d) (h2:d<=1/2) (hy:1<=|y|) : (1/2:ℝ)*|a4Step1D d y true|+(1/2:ℝ)*|a4Step1D d y false|=(1 - d/2)*|y|+(2 - d)/2:=by
 unfold a4Step1D;simp only[Bool.true_eq_false,↓reduceIte];rcases le_or_gt 1 y with h1 | h1
 . rw[max_eq_right (by linarith:0<=y+1),max_eq_left (by linarith:-y+1<=0),mul_zero,add_zero,abs_of_pos (by linarith:0<y),show y - (2 - d)*(y+1)=-((1 - d)*y+(2 - d)) by ring,abs_neg,abs_of_pos (by nlinarith)];ring
 . have h4:y<=-1:=by rcases le_or_gt 0 y with h0 | h0<;>[rw[abs_of_nonneg h0] at hy;rw[abs_of_neg h0] at hy]<;>linarith
   rw[max_eq_left (by linarith:y+1<=0),max_eq_right (by linarith:0<=-y+1),mul_zero,sub_zero,abs_of_neg (by linarith:y<0),show y+(2 - d)*(-y+1)=(1 - d)*(-y)+(2 - d) by ring,abs_of_pos (by nlinarith)];ring
lemma zs {d:ℝ} (h1:0<d) (h0:d<=1/2):∀ (m:ℕ) (w:Fin (m+1)->Bool),1<=|a4Limit1D d w|:=by
 intro m;induction m with
 | zero=>
   intro w;change 1<=|a4Step1D d 0 (w (Fin.last 0))|;cases w (Fin.last 0)<;>simp only[a4Step1D,↓reduceIte,Bool.true_eq_false]
   . rw[show 0 - (2 - d)*max (0:ℝ) (0+1)=-(2 - d) by simp,abs_neg,abs_of_pos (by linarith)];linarith
   . rw[show 0+(2 - d)*max (0:ℝ) (-0+1)=2 - d by simp,abs_of_pos (by linarith)];linarith
 | succ k ih=>intro w;exact zq h1 h0 (ih (Fin.init w)) _
def theoremA4_1d_limit_recurrence_stmt : Prop :=
  ∀ (δ : ℝ) (h : ℕ), 0 < δ → δ ≤ 1 / 2 → 1 ≤ h →
    let p : Bool → ℝ := fun _ => 1 / 2
    let m1 := iidExpect p (fun ω : Fin h → Bool => |a4Limit1D δ ω|)
    m1 = ((2 - δ) / δ) * (1 - (1 - δ) * (1 - δ / 2) ^ (h - 1)) ∧
    m1 ^ 2 ≤ iidExpect p (fun ω : Fin h → Bool => (a4Limit1D δ ω) ^ 2)
theorem theoremA4_1d_limit_recurrence : theoremA4_1d_limit_recurrence_stmt := by
 intro d h h1 h0 hh;let p:Bool->ℝ:=λ _=>1/2;have hp:∀ b,0<=p b:=λ _=>by norm_num [p]
 have h2:∑ b:Bool,p b=1:=by simp[p]
 have h6:iidExpect p (λ w:Fin h->Bool=>|a4Limit1D d w|)=((2 - d)/d)*(1 - (1 - d)*(1 - d/2)^(h - 1)):=by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le' hh;clear hh;induction m with
  | zero=>
   rw[qp];simp only[Nat.add_sub_cancel,pow_zero,mul_one,p,iidProb,univ_eq_empty,prod_empty,one_mul,Fintype.sum_unique,Fintype.sum_bool];have hf:|a4Step1D d 0 false|=2 - d:=by simp only[a4Step1D,↓reduceIte,zero_add,max_eq_right zero_le_one,mul_one,zero_sub,abs_neg,abs_of_pos (by linarith:0<2 - d)]
   have ht:|a4Step1D d 0 true|=2 - d:=by simp only[a4Step1D,Bool.true_eq_false,↓reduceIte,neg_zero,zero_add,max_eq_right zero_le_one,mul_one,abs_of_pos (by linarith:0<2 - d)]
   change (1/2:ℝ)*|a4Step1D d 0 true|+(1/2:ℝ)*|a4Step1D d 0 false|=_;rw[ht,hf];field_simp;ring
  | succ k ih=>
   have h5:∀ w:Fin (k+1)->Bool,∑ b:Bool,p b*|a4Limit1D d (Fin.snoc (α:=λ _=>Bool) w b)|=(1 - d/2)*|a4Limit1D d w|+(2 - d)/2:=λ w=>by
    have hi:∀ b,Fin.init (Fin.snoc (α:=λ _=>Bool) w b)=w:=λ b=>by ext i;simp[Fin.init,Fin.snoc]
    rw[Fintype.sum_bool,show a4Limit1D d (Fin.snoc (α:=λ _=>Bool) w true)=a4Step1D d (a4Limit1D d w) true by rw[a4Limit1D,hi,Fin.snoc_last],
     show a4Limit1D d (Fin.snoc (α:=λ _=>Bool) w false)=a4Step1D d (a4Limit1D d w) false by rw[a4Limit1D,hi,Fin.snoc_last]]
    exact zr h1 h0 (zs h1 h0 k w)
   rw[qq p _ _ h5,qi,ql,qh h2 (k+1),ih];simp only[Nat.add_sub_cancel];rw[pow_succ];field_simp;ring
 refine ⟨h6,?_⟩;set m1:=iidExpect p (λ w:Fin h->Bool=>|a4Limit1D d w|)
 have h3:0<=iidExpect p (λ w:Fin h->Bool=>(|a4Limit1D d w| - m1)^2):=qn hp λ _=>sq_nonneg _;have h7:iidExpect p (λ w:Fin h->Bool=>(|a4Limit1D d w| - m1)^2)=iidExpect p (λ w:Fin h->Bool=>(a4Limit1D d w)^2) - m1^2:=by
  have h4:∀ w:Fin h->Bool,(|a4Limit1D d w| - m1)^2=(a4Limit1D d w)^2+((-2*m1)*|a4Limit1D d w|+m1^2):=λ w=>by rw[sub_sq,sq_abs];ring
  simp_rw [h4];rw[qi,qi,ql,qh h2 h];ring
 linarith
noncomputable def zt (b_eta θ : ℝ):∀ {h:ℕ},(Fin h->Bool)->ℝ × ℝ
  | 0,_=>(0,0)
  | _+1,ω=>let prev:=zt b_eta θ (Fin.init ω)
      if ω (Fin.last _)=false then let d:=b_eta*max 0 (1+prev.1*cos θ+prev.2*sin θ);(prev.1 - d*cos θ,prev.2 - d*sin θ)
      else let d:=b_eta*max 0 (1 - prev.1*cos θ+prev.2*sin θ);(prev.1+d*cos θ,prev.2 - d*sin θ)
lemma zu (d:ℝ):∀ {h:ℕ} (w:Fin h->Bool),zt (2 - d) 0 w=(a4Limit1D d w,0):=by
 intro h;induction h with
 | zero=>intro _;rfl
 | succ k ih=>intro w;simp only[zt,a4Limit1D,a4Step1D,ih (Fin.init w),cos_zero,sin_zero,mul_one,mul_zero,add_zero,sub_zero];split_ifs<;>congr 1<;>ring_nf
lemma zv (b_eta:ℝ):∀ {h:ℕ} (w:Fin h->Bool),Continuous (λ q:ℝ=>zt b_eta q w):=by
 intro h;induction h with
 | zero=>intro _;exact continuous_const
 | succ k ih=>
  intro w;have hp:=ih (Fin.init w);have h1:=continuous_fst.comp hp;have h2:=continuous_snd.comp hp;simp only[zt];split_ifs
  . have hd:Continuous (λ q:ℝ=>b_eta*max 0 (1+(zt b_eta q (Fin.init w)).1*cos q+(zt b_eta q (Fin.init w)).2*sin q)):=
     continuous_const.mul (continuous_const.max ((continuous_const.add (h1.mul Real.continuous_cos)).add (h2.mul Real.continuous_sin)))
    exact Continuous.prodMk (h1.sub (hd.mul Real.continuous_cos)) (h2.sub (hd.mul Real.continuous_sin))
  . have hd:Continuous (λ q:ℝ=>b_eta*max 0 (1 - (zt b_eta q (Fin.init w)).1*cos q+(zt b_eta q (Fin.init w)).2*sin q)):=
     continuous_const.mul (continuous_const.max ((continuous_const.sub (h1.mul Real.continuous_cos)).add (h2.mul Real.continuous_sin)))
    exact Continuous.prodMk (h1.add (hd.mul Real.continuous_cos)) (h2.sub (hd.mul Real.continuous_sin))
lemma zw (β η q:ℝ) (h0:sin q≠0) : ∀ {h:ℕ} (c:Fin h->Bool),sgdTraj (λ b=>halfSpaceGrad β (a4Normal q b)) η (a4Init q) c - a4Init q=es (0:Fin 2) (zt (β*η) q c).1+es (1:Fin 2) (zt (β*η) q c).2:=by
 intro h;induction h with
 | zero=>intro c;ext i;fin_cases i<;>simp[sgdTraj,zt,es,EuclideanSpace.single_apply]
 | succ k ih=>
  intro c;have hp:=ih (Fin.init c);set w:=zt (β*η) q (Fin.init c);have hx:sgdTraj (λ b=>halfSpaceGrad β (a4Normal q b)) η (a4Init q) (Fin.init c)=es (0:Fin 2) w.1+es (1:Fin 2) (1/sin q+w.2):=by
   rw[show sgdTraj (λ b=>halfSpaceGrad β (a4Normal q b)) η (a4Init q) (Fin.init c)=a4Init q+(es (0:Fin 2) w.1+es (1:Fin 2) w.2) by rw[<- hp];abel];ext i;fin_cases i<;>simp[a4Init,es,EuclideanSpace.single_apply]
  have h2:⟪a4Normal q false,sgdTraj (λ b=>halfSpaceGrad β (a4Normal q b)) η (a4Init q) (Fin.init c)⟫=1+w.1*cos q+w.2*sin q:=by rw[hx,PiLp.inner_apply,Fin.sum_univ_two];simp[a4Normal,es,EuclideanSpace.single_apply];field_simp;ring
  have h1:⟪a4Normal q true,sgdTraj (λ b=>halfSpaceGrad β (a4Normal q b)) η (a4Init q) (Fin.init c)⟫=1 - w.1*cos q+w.2*sin q:=by rw[hx,PiLp.inner_apply,Fin.sum_univ_two];simp[a4Normal,es,EuclideanSpace.single_apply];field_simp;ring
  conv_lhs=>rw[sgdTraj]
  change (sgdTraj (λ b=>halfSpaceGrad β (a4Normal q b)) η (a4Init q) (Fin.init c) - η•halfSpaceGrad β (a4Normal q (c (Fin.last k))) _) - a4Init q=_
  cases hb:c (Fin.last k)
  . simp only[zt,hb,↓reduceIte,halfSpaceGrad];rw[h2,hx];ext i;fin_cases i<;>simp[a4Normal,a4Init,es,EuclideanSpace.single_apply]<;>ring
  . simp only[zt,hb,Bool.true_eq_false,↓reduceIte,halfSpaceGrad];rw[h1,hx];ext i;fin_cases i<;>simp[a4Normal,a4Init,es,EuclideanSpace.single_apply]<;>ring
def theoremA4_lemma3_sharpness_2d_stmt : Prop :=
  ∀ (β δ : ℝ), 0 < β → 0 < δ → δ ≤ 1 / 2 →
    let η := (2 - δ) / β; let h := Nat.floor (1 / δ); let p : Bool → ℝ := fun _ => 1 / 2
    ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi / 4 ∧
      let F1 := (1 / 2 : ℝ) * (halfSpaceLoss β (a4Normal θ false) (a4Init θ) + halfSpaceLoss β (a4Normal θ true) (a4Init θ))
      ((29 / 100 : ℝ) * (2 - δ) * η * (h : ℝ) / δ) * F1 ≤
        iidExpect p (fun ω : Fin h → Bool => ‖sgdTraj (fun b => halfSpaceGrad β (a4Normal θ b)) η (a4Init θ) ω - a4Init θ‖ ^ 2)
theorem theoremA4_lemma3_sharpness_2d : theoremA4_lemma3_sharpness_2d_stmt := by
 intro d f hu h1 hf;set e:=(2 - f)/d;set h:=Nat.floor (1/f);let p:Bool->ℝ:=λ _=>1/2;have hs:1<=h:=Nat.le_floor (by rw[Nat.cast_one,le_div_iff₀ h1];linarith);have ha:(h:ℝ)<=1/f:=Nat.floor_le (by positivity);have hb:1/f<(h:ℝ)+1:=Nat.lt_floor_add_one (1/f);have ho:0<2 - f:=(by linarith);have h4:((29/100:ℝ)*(2 - f)*e*(h:ℝ)/f)*(d/2) < iidExpect p (λ w:Fin h->Bool=>(a4Limit1D f w)^2):=by
  obtain ⟨hv,hj⟩:=theoremA4_1d_limit_recurrence f h h1 hf hs;have hm:exp (-(1/2:ℝ))<=48/79:=by have ht:=sum_le_exp_of_nonneg (by norm_num:(0:ℝ)<=1/2) 4;simp[sum_range_succ,Nat.factorial] at ht;rw[exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)];linarith
  have hq:(1 - f)*(1 - f/2)^(h - 1)<=exp (-(1/2:ℝ)):=by
   have h2:=pl (by linarith) (by linarith[add_one_le_exp (-(f/2))] : 1 - f/2<=exp (-(f/2))) (h - 1);rw[<- exp_nat_mul] at h2;have h3:(1 - f)*(1 - f/2)^(h - 1)<=exp (-f+((h - 1:ℕ):ℝ)*-(f/2)):=by rw[exp_add];exact mul_le_mul (by linarith[add_one_le_exp (-f)]) h2 (pow_nonneg (by linarith) _) (exp_pos _).le
   have hn:-f+((h - 1:ℕ):ℝ)*-(f/2)<=-(1/2:ℝ):=by
    have hp:1<f*((h:ℝ)+1):=by have:=mul_lt_mul_of_pos_left hb h1;rwa [mul_one_div_cancel h1.ne'] at this
    rw[q3 hs,Nat.cast_one];linarith
   exact h3.trans (exp_le_exp.mpr hn)
  have h8:((31/79:ℝ)*((2 - f)/f))<=iidExpect p (λ w:Fin h->Bool=>|a4Limit1D f w|):=by rw[hv];exact (ml (by linarith:(31/79:ℝ)<=1 - (1 - f)*(1 - f/2)^(h - 1)) (div_nonneg ho.le h1.le)).trans_eq' (by ring)
  have hk:((29/100:ℝ)*(2 - f)*e*(h:ℝ)/f)*(d/2)<=(29/200:ℝ)*((2 - f)/f)^2:=by
   rw[show ((29/100:ℝ)*(2 - f)*e*(h:ℝ)/f)*(d/2)=(29/200:ℝ)*((2 - f)^2/f)*h by dsimp[e];field_simp;ring];exact (ml ha (by positivity)).trans_eq (by ring)
  have hw:(29/200:ℝ)*((2 - f)/f)^2<((31/79:ℝ)*((2 - f)/f))^2:=by rw[mul_pow];exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  exact (hk.trans_lt hw).trans_le ((pl (by positivity) h8 2).trans hj)
 let Ψ : ℝ->ℝ:=λ q=>iidExpect p (λ w:Fin h->Bool=>(zt (2 - f) q w).1^2+(zt (2 - f) q w).2^2);have hg:Continuous Ψ:=by unfold Ψ iidExpect;refine continuous_finset_sum _ λ w _=>continuous_const.mul ?_;have hc:=zv (2 - f) w;exact ((continuous_fst.comp hc).pow 2).add ((continuous_snd.comp hc).pow 2)
 have hh:Ψ 0=iidExpect p (λ w:Fin h->Bool=>(a4Limit1D f w)^2):=by unfold Ψ iidExpect;exact sum_congr rfl λ w _=>by dsimp only;rw[zu];ring
 set h0:=((29/100:ℝ)*(2 - f)*e*(h:ℝ)/f)*(d/2);have h7:=Metric.tendsto_nhds.mp (hg.tendsto 0) (Ψ 0 - h0) (sub_pos.mpr (hh ▸ h4));rw[Metric.eventually_nhds_iff] at h7;obtain ⟨r,hr,he⟩:=h7;let q:=min (r/2) (Real.pi/8);have h5:0<q:=lt_min (by positivity) (by linarith[Real.pi_pos]);have h6:q<Real.pi/4:=(min_le_right _ _).trans_lt (by linarith[Real.pi_pos]);have h9:h0<=Ψ q:=by have hd:=he (by rw[Real.dist_eq,sub_zero,abs_of_pos h5];exact (min_le_left _ _).trans_lt (by linarith));rw[Real.dist_eq,abs_lt] at hd;linarith
 refine ⟨q,h5,h6,?_⟩;rw[(theoremA4_halfspace_properties d q hu h5 h6).2.2.2.2.2]
 have hi:0<sin q:=sin_pos_of_pos_of_lt_pi h5 (by linarith[Real.pi_pos]);have hl:iidExpect p (λ w:Fin h->Bool=>‖sgdTraj (λ b=>halfSpaceGrad d (a4Normal q b)) e (a4Init q) w - a4Init q‖^2)=Ψ q:=by
  unfold Ψ iidExpect;refine sum_congr rfl λ w _=>congrArg _ ?_;dsimp only;rw[zw d e q hi.ne' w,show d*e=2 - f by dsimp[e];field_simp,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two];simp[es,EuclideanSpace.single_apply]
 rw[hl];exact h9
def propositionB0_universal_reduction_stmt : Prop :=
  ∀ {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Ω → ℝ) (f : Ω → E → ℝ) (g : Ω → E → E) (β η : ℝ) (x₁ xstar : E) (m : ℕ),
    (∀ z, 0 ≤ p z) → (∑ z : Ω, p z = 1) → 0 < β → 0 < η → β * η < 2 →
    (∀ z x, HasFDerivAt (f z) (innerSL ℝ (g z x)) x) →
    (∀ z x y, ‖g z y - g z x‖ ≤ β * ‖y - x‖) →
    (∀ z x y, f z x + ⟪g z x, y - x⟫ ≤ f z y) → (∀ z, g z xstar = 0) →
    let d_t := iidExpect p (fun ω : Fin m → Ω => ‖sgdTraj g η x₁ ω - xstar‖ ^ 2)
    let d_next := iidExpect p (fun ω : Fin (m + 1) → Ω => ‖sgdTraj g η x₁ ω - xstar‖ ^ 2)
    let risk := iidExpect p (fun ω : Fin (m + 1) → Ω => f (ω (Fin.last m)) (sgdTraj g η x₁ (Fin.init ω)) - f (ω (Fin.last m)) xstar)
    let sigma_sq := iidExpect p (fun ω : Fin (m + 1) → Ω => ‖g (ω (Fin.last m)) (sgdTraj g η x₁ (Fin.init ω))‖ ^ 2)
    risk ≤ (d_t - d_next) / (2 * η * min 1 (2 - β * η)) ∧ sigma_sq ≤ (β / (η * (2 - β * η))) * (d_t - d_next)
theorem propositionB0_universal_reduction : propositionB0_universal_reduction_stmt := by
 intro c E _ _ _ p f g b e d s m hp he hd hk hf h4 h8 h5 h3;dsimp only;have hi:0<2 - b*e:=(by linarith);have h7:0<min (1:ℝ) (2 - b*e):=lt_min zero_lt_one hi;have h6:∀ z y,f z s<=f z y:=λ z y=>by have:=h5 z s y;rwa [h3 z,inner_zero_left,add_zero] at this
 have hg:∀ w:Fin (m+1)->c,let z:=w (Fin.last m);let x:=sgdTraj g e d (Fin.init w)
     2*e*min 1 (2 - b*e)*(f z x - f z s)<=‖x - s‖^2 - ‖sgdTraj g e d w - s‖^2/\
     (e*(2 - b*e)/b)*‖g z x‖^2<=‖x - s‖^2 - ‖sgdTraj g e d w - s‖^2:=λ w=>by
  set z:=w (Fin.last m);set x:=sgdTraj g e d (Fin.init w);have ha:‖x - s‖^2 - ‖sgdTraj g e d w - s‖^2=2*e*⟪g z x,x - s⟫ - e^2*‖g z x‖^2:=by rw[show sgdTraj g e d w - s=(x - s) - e•g z x by simp only[sgdTraj,z,x];abel,qa]
  have hc:=qw hd (h4 z) (h8 z) (h5 z) (h3 z) x;have h9:=qv hd (h4 z) (h8 z) (h6 z) x;have hh:2*e*(f z x - f z s)+(e/b - e^2)*‖g z x‖^2<=‖x - s‖^2 - ‖sgdTraj g e d w - s‖^2:=by
   rw[ha];have:=ml hc (by positivity:0<=2*e);have:2*e*(1/(2*b)*‖g z x‖^2)=(e/b)*‖g z x‖^2:=(by field_simp);linarith
  constructor
  . by_cases hb:b*e<=1
    . rw[min_eq_left (by linarith),mul_one]
      have:0<=e/b - e^2:=by
       have:e^2<=e/b:=by rw[le_div_iff₀ hd];nlinarith
       linarith
      linarith[mul_nonneg this (sq_nonneg ‖g z x‖)]
    . push_neg at hb;rw[min_eq_right (by linarith)]
      have hj:0<=e^2 - e/b:=by
       have:e/b<=e^2:=by rw[div_le_iff₀ hd];nlinarith
       linarith
      have:=ml h9 hj
      have:2*e*(f z x - f z s) - (e^2 - e/b)*(2*b*(f z x - f z s))=2*e*(2 - b*e)*(f z x - f z s):=(by field_simp; ring)
      linarith
  . have h1:(1/b)*‖g z x‖^2<=⟪g z x,x - s⟫:=by
     have:=dr h9 (by positivity:0<=2*b)
     have:2*b*(f z x - f z s)/(2*b)=f z x - f z s:=(by field_simp)
     have:‖g z x‖^2/(2*b)=(1/(2*b))*‖g z x‖^2:=(by ring)
     have:(1/(2*b))*‖g z x‖^2+(1/(2*b))*‖g z x‖^2=(1/b)*‖g z x‖^2:=(by field_simp; ring)
     linarith
    rw[ha];have:=ml h1 (by positivity:0<=2*e);have:2*e*(1/b*‖g z x‖^2) - e^2*‖g z x‖^2=(e*(2 - b*e)/b)*‖g z x‖^2:=(by field_simp);linarith
 have h0:iidExpect p (λ w:Fin m->c=>‖sgdTraj g e d w - s‖^2) - iidExpect p (λ w:Fin (m+1)->c=>‖sgdTraj g e d w - s‖^2)=
     iidExpect p (λ w:Fin (m+1)->c=>‖sgdTraj g e d (Fin.init w) - s‖^2 - ‖sgdTraj g e d w - s‖^2):=by rw[qk];congr 1;exact (qr he _).symm
 constructor
 . have h1:=qm hp λ w=>(hg w).1;rw[ql,<- h0] at h1;rw[le_div_iff₀' (by positivity)];exact h1
 . have h1:=qm hp λ w=>(hg w).2;rw[ql,<- h0] at h1
   have h2:=ml h1 (by positivity:0<=b/(e*(2 - b*e)));rwa [<- mul_assoc,show b/(e*(2 - b*e))*(e*(2 - b*e)/b)=1 by field_simp,one_mul] at h2
abbrev Em (m:ℕ):=ES (Fin (m+1))
def projStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a x : E) : E := x - halfSpaceGrad 1 a x

lemma zx {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a:E):projStep a 0=0:=by simp[projStep,halfSpaceGrad]
def projRun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {t : ℕ} (a : Fin t → E) (x₁ : E) (skip : Option (Fin t)) : (k : ℕ) → k ≤ t → E
  | 0, _ => x₁
  | k + 1, hk => let prev := projRun a x₁ skip k (Nat.le_of_succ_le hk); if skip = some ⟨k, hk⟩ then prev else projStep (a ⟨k, hk⟩) prev

lemma zy {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {t:ℕ} (a:Fin t->E) (b:E) (skip:Option (Fin t)) {k₁ k₂ : ℕ} (h1:k₁<=t) (h0:k₂<=t) (h:k₁=k₂):projRun a b skip k₁ h1=projRun a b skip k₂ h0:=by subst h;rfl
noncomputable def b2Init (m : ℕ) : Em m := ∑ r : Fin m, es r.succ (1 / sqrt (m : ℝ))
noncomputable def b2Normal (m : ℕ) (s : Fin (3 * m)) : Em m :=
  if h1 : s.1 < m then es ⟨s.1 + 1, by omega⟩ 1
  else if (s.1 - m) % 2 = 0 then (1 / sqrt 2) • (es ⟨(s.1 - m) / 2 + 1, by omega⟩ (1 : ℝ) - es 0 1)
  else es ⟨(s.1 - m) / 2 + 1, by omega⟩ 1

lemma zz {n:ℕ} (i:Fin n) (x:ES (Fin n)):⟪es i (1:ℝ),x⟫=x i:=by
 rw[PiLp.inner_apply,sum_eq_single i (λ b _ h=>by simp[es,EuclideanSpace.single_apply,h]) (λ h=>absurd (mem_univ i) h)];simp[es,EuclideanSpace.single_apply]
lemma zA {m:ℕ} (hm:1<=m):‖b2Init m‖^2=1:=by
 rw[EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ];have h0:b2Init m 0=0:=by unfold b2Init;rw[qe];exact sum_eq_zero λ r _=>by simp[es,EuclideanSpace.single_apply,(Fin.succ_ne_zero r).symm]
 have hs:∀ r:Fin m,b2Init m r.succ=1/sqrt (m:ℝ):=λ r=>by unfold b2Init;rw[qe,sum_eq_single r (λ b _ h=>by simp[es,EuclideanSpace.single_apply,show r.succ≠b.succ from λ e=>h (Fin.succ_inj.mp e).symm]) (λ h=>absurd (mem_univ r) h)];simp[es,EuclideanSpace.single_apply]
 rw[h0,norm_zero,zero_pow (by norm_num:2≠0),zero_add];simp_rw [show ∀ r:Fin m,‖b2Init m r.succ‖^2=(1/sqrt (m:ℝ))^2 by intro r;rw[hs r,Real.norm_eq_abs,sq_abs],sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];have:(0:ℝ)<m:=(by positivity);rw[div_pow,one_pow,sq_sqrt this.le];field_simp
lemma zB (m:ℕ) (s:Fin (3*m)):‖b2Normal m s‖=1:=by
 have:‖b2Normal m s‖^2=1:=by
  unfold b2Normal;split_ifs with h1 h2
  . simp[es]
  . set q:=(s.1 - m)/2;have h0:(⟨q+1,(by omega)⟩ : Fin (m+1))≠0:=λ h=>by have:=congrArg Fin.val h;simp at this
    rw[norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,div_pow,one_pow,sq_sqrt (by norm_num:(0:ℝ)<=2),EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ];set d:Em m:=es (⟨q+1,(by omega)⟩ : Fin (m+1)) (1:ℝ) - es 0 1;have hz:‖d 0‖^2=1:=by simp[d,es,EuclideanSpace.single_apply,h0.symm]
    have ht:∑ i:Fin m,‖d i.succ‖^2=1:=by
     rw[sum_eq_single (⟨q,(by omega)⟩ : Fin m)]
     . simp[d,es,EuclideanSpace.single_apply]
     . intro b _ h3;have:b.succ≠(⟨q+1,(by omega)⟩ : Fin (m+1)):=λ h=>h3 (by ext;have:=congrArg Fin.val h;simpa using this)
       simp[d,es,EuclideanSpace.single_apply,this]
     . intro h;exact absurd (mem_univ _) h
    rw[hz,ht];norm_num
  . simp[es]
 nlinarith[norm_nonneg (b2Normal m s)]
lemma zC {m:ℕ} (hm:1<=m) (skip:Option (Fin (3*m))) : ∀ (k:ℕ) (hk:k<=m),projRun (b2Normal m) (b2Init m) skip k (by omega)=∑ r:Fin m,if k<=r.1\/skip=some ⟨r.1,(by omega)⟩ then es r.succ (1/sqrt (m:ℝ)) else 0:=by
 have h4:(0:ℝ)<m:=q0 (by omega);have h2:0<1/sqrt (m:ℝ):=(by positivity);intro k;induction k with
 | zero=>intro _;simp[projRun,b2Init]
 | succ k ih=>
  intro hk;simp only[projRun,ih (Nat.le_of_succ_le hk)];have h8:b2Normal m ⟨k,(by omega)⟩=es ⟨k+1,(by omega)⟩ 1:=by simp[b2Normal,show k<m by omega]
  by_cases h0:skip=some ⟨k,(by omega)⟩
  . rw[if_pos h0];refine sum_congr rfl λ r _=>?_
    have h1:(k<=r.1\/skip=some ⟨r.1,(by omega)⟩)↔(k+1<=r.1\/skip=some ⟨r.1,(by omega)⟩):=by
     rw[h0];constructor<;>rintro (h | h)
     . by_cases he:r.1=k
       . exact Or.inr (by congr 1;ext;exact he.symm)
       . exact Or.inl (by omega)
     . exact Or.inr h
     . exact Or.inl (by omega)
     . exact Or.inr h
    by_cases hc:k<=r.1\/skip=some ⟨r.1,(by omega)⟩<;>[rw[if_pos hc,if_pos (h1.mp hc)];rw[if_neg hc,if_neg (mt h1.mpr hc)]]
  . rw[if_neg h0];simp only[projStep,halfSpaceGrad,h8,one_mul]
    set v:=∑ r:Fin m,if k<=r.1\/skip=some ⟨r.1,(by omega)⟩ then es r.succ (1/sqrt (m:ℝ)) else (0:Em m);have h5:⟪es (⟨k+1,(by omega)⟩ : Fin (m+1)) (1:ℝ),v⟫=1/sqrt (m:ℝ):=by
     rw[zz];dsimp[v];rw[qe,sum_eq_single (⟨k,(by omega)⟩ : Fin m)]
     . rw[if_pos (Or.inl le_rfl)];simp[es,EuclideanSpace.single_apply]
     . intro b _ h3;by_cases hc:k<=b.1\/skip=some ⟨b.1,(by omega)⟩
       . rw[if_pos hc];simp[es,EuclideanSpace.single_apply,show (⟨k+1,(by omega)⟩ : Fin (m+1))≠b.succ from λ h=>h3 (Fin.ext (Nat.succ.inj (congrArg Fin.val h)).symm)]
       . rw[if_neg hc];rfl
     . intro h;exact absurd (mem_univ _) h
    rw[h5,max_eq_right h2.le];ext i;simp only[PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul];dsimp[v];rw[qe,qe];have h6:(∑ r:Fin m,(if k<=r.1\/skip=some ⟨r.1,(by omega)⟩ then (es r.succ (1/sqrt (m:ℝ)):Em m) else 0) i) -
        (∑ r:Fin m,(if k+1<=r.1\/skip=some ⟨r.1,(by omega)⟩ then (es r.succ (1/sqrt (m:ℝ)):Em m) else 0) i)=(1/sqrt (m:ℝ))*(es (⟨k+1,(by omega)⟩ : Fin (m+1)) (1:ℝ)) i:=by
     rw[<- sum_sub_distrib,sum_eq_single (⟨k,(by omega)⟩ : Fin m)]
     . rw[if_pos (Or.inl le_rfl),if_neg (by push_neg;exact ⟨by dsimp;omega,h0⟩)];simp[es,EuclideanSpace.single_apply]
     . intro r _ h3;have h7:r.1≠k:=λ h=>h3 (Fin.ext h)
       have h1:(k<=r.1\/skip=some ⟨r.1,(by omega)⟩)↔(k+1<=r.1\/skip=some ⟨r.1,(by omega)⟩):=by constructor<;>rintro (h | h)<;>[exact Or.inl (by omega);exact Or.inr h;exact Or.inl (by omega);exact Or.inr h]
       by_cases hc:k<=r.1\/skip=some ⟨r.1,(by omega)⟩<;>[rw[if_pos hc,if_pos (h1.mp hc),sub_self];rw[if_neg hc,if_neg (mt h1.mpr hc),sub_self]]
     . intro h;exact absurd (mem_univ _) h
    linarith
lemma zD {m:ℕ} (skip:Option (Fin (3*m))) (hz:projRun (b2Normal m) (b2Init m) skip m (by omega)=0) : ∀ (j:ℕ) (hj:m+j<=3*m),projRun (b2Normal m) (b2Init m) skip (m+j) hj=0:=by
 intro j;induction j with
 | zero=>intro _;simpa using hz
 | succ j ih=>intro hj;rw[zy _ _ _ hj (show (m+j)+1<=3*m by omega) (by omega)];simp only[projRun,ih (by omega)];split_ifs<;>[rfl;exact zx _]
lemma zE {m:ℕ} (hm:1<=m) (r:Fin m) : projRun (b2Normal m) (b2Init m) (some ⟨r.1,(by omega)⟩) (3*m) le_rfl=es (0:Fin (m+1)) (1/(2*sqrt (m:ℝ))):=by
 have h4:(0:ℝ)<m:=(by positivity);set c:=1/sqrt (m:ℝ);set er:Em m:=es r.succ 1;set e0:Em m:=es 0 1;have h0:r.succ≠(0:Fin (m+1)):=Fin.succ_ne_zero r;have h2:(projRun (b2Normal m) (b2Init m) (some ⟨r.1,(by omega)⟩)) m (by omega)=c•er:=by
  rw[zC hm _ m le_rfl,sum_eq_single r]
  . rw[if_pos (Or.inr rfl)];ext i;simp[c,er,es,EuclideanSpace.single_apply]
  . intro b _ h1;rw[if_neg (by push_neg;refine ⟨b.isLt,λ h=>h1 (Fin.ext ?_)⟩;have:=congrArg (λ o=>o.map Fin.val) h;simp at this;exact this.symm)]
  . intro h;exact absurd (mem_univ r) h
 have h6:∀ (j:ℕ) (hj:j<=2*r.1),(projRun (b2Normal m) (b2Init m) (some ⟨r.1,(by omega)⟩)) (m+j) (by have:=r.isLt;omega)=c•er:=by
  intro j;induction j with
  | zero=>intro _;simpa using h2
  | succ j ih=>
   intro hj;have h1:some (⟨r.1,(by omega)⟩ : Fin (3*m))≠some ⟨m+j,by have:=r.isLt;omega⟩:=λ h=>by have:=congrArg (λ o=>o.map Fin.val) h;simp at this;omega
   rw[zy _ _ _ (show m+(j+1)<=3*m by have:=r.isLt;omega) (show (m+j)+1<=3*m by have:=r.isLt;omega) (by omega)];conv_lhs=>rw[projRun]
   rw[ih (by omega),if_neg h1];unfold projStep halfSpaceGrad;have hc:⟪b2Normal m ⟨m+j,by have:=r.isLt;omega⟩,c•er⟫=0:=by
    unfold b2Normal;simp only[show ¬ (m+j<m) by omega,↓reduceDIte,Nat.add_sub_cancel_left];have h8:(⟨j/2+1,by have:=r.isLt;omega⟩ : Fin (m+1))≠r.succ:=λ h=>by have:=congrArg Fin.val h;simp at this;omega
    split_ifs
    . rw[real_inner_smul_left,real_inner_smul_right,inner_sub_left,zz,zz];simp[er,es,EuclideanSpace.single_apply,h8,h0.symm]
    . rw[real_inner_smul_right,zz];simp[er,es,EuclideanSpace.single_apply,h8]
   rw[hc,max_self,mul_zero,zero_smul,sub_zero]
 have hb:(projRun (b2Normal m) (b2Init m) (some ⟨r.1,(by omega)⟩)) (m+2*r.1+1) (by omega)=(c/2)•(er+e0):=by
  have h1:some (⟨r.1,(by omega)⟩ : Fin (3*m))≠some ⟨m+2*r.1,(by omega)⟩:=λ h=>by have:=congrArg (λ o=>o.map Fin.val) h;simp at this;omega
  conv_lhs=>rw[projRun]
  rw[h6 (2*r.1) le_rfl,if_neg h1];have h3:b2Normal m ⟨m+2*r.1,(by omega)⟩=(1/sqrt 2)•(er - e0):=by unfold b2Normal;simp only[show ¬ (m+2*r.1<m) by omega,↓reduceDIte,Nat.add_sub_cancel_left,Nat.mul_div_right _ (by norm_num:0<2),Nat.mul_mod_right,↓reduceIte];rfl
  unfold projStep halfSpaceGrad;rw[h3,one_mul];have hd:⟪(1/sqrt 2)•(er - e0),c•er⟫=c/sqrt 2:=by rw[real_inner_smul_left,real_inner_smul_right,inner_sub_left,zz,zz];simp[er,es,EuclideanSpace.single_apply,h0.symm];ring
  rw[hd,max_eq_right (by positivity),smul_smul,show c/sqrt 2*(1/sqrt 2)=c/2 by rw[div_mul_div_comm,mul_one,mul_self_sqrt (by norm_num)]];ext i;simp[PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply];ring
 have ha:(projRun (b2Normal m) (b2Init m) (some ⟨r.1,(by omega)⟩)) (m+2*r.1+2) (by omega)=(c/2)•e0:=by
  have h1:some (⟨r.1,(by omega)⟩ : Fin (3*m))≠some ⟨m+2*r.1+1,(by omega)⟩:=λ h=>by have:=congrArg (λ o=>o.map Fin.val) h;simp at this;omega
  conv_lhs=>rw[projRun]
  rw[hb,if_neg h1];have h3:b2Normal m ⟨m+2*r.1+1,(by omega)⟩=er:=by unfold b2Normal;simp only[show ¬ (m+2*r.1+1<m) by omega,↓reduceDIte,show m+2*r.1+1 - m=2*r.1+1 by omega,show (2*r.1+1)/2=r.1 by omega,show (2*r.1+1) % 2≠0 by omega,↓reduceIte];rfl
  unfold projStep halfSpaceGrad;rw[h3,one_mul];have hd:⟪er,(c/2)•(er+e0)⟫=c/2:=by rw[real_inner_smul_right,inner_add_right,zz,zz];simp[er,e0,es,EuclideanSpace.single_apply,h0]
  rw[hd,max_eq_right (by positivity)];ext i;simp[PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply]
 have h7:∀ (j:ℕ) (hj:m+2*r.1+2+j<=3*m),(projRun (b2Normal m) (b2Init m) (some ⟨r.1,(by omega)⟩)) (m+2*r.1+2+j) hj=(c/2)•e0:=by
  intro j;induction j with
  | zero=>intro _;simpa using ha
  | succ j ih=>
   intro hj;have h1:some (⟨r.1,(by omega)⟩ : Fin (3*m))≠some ⟨m+2*r.1+2+j,(by omega)⟩:=λ h=>by have:=congrArg (λ o=>o.map Fin.val) h;simp at this;omega
   rw[zy _ _ _ hj (show (m+2*r.1+2+j)+1<=3*m by omega) (by omega)];conv_lhs=>rw[projRun]
   rw[ih (by omega),if_neg h1];unfold projStep halfSpaceGrad;have h5:⟪b2Normal m ⟨m+2*r.1+2+j,(by omega)⟩,(c/2)•e0⟫<=0:=by
    unfold b2Normal;simp only[show ¬ (m+2*r.1+2+j<m) by omega,↓reduceDIte];have h9:(⟨(m+2*r.1+2+j - m)/2+1,(by omega)⟩ : Fin (m+1))≠0:=λ h=>by have:=congrArg Fin.val h;simp at this
    split_ifs
    . rw[real_inner_smul_left,real_inner_smul_right,inner_sub_left,zz,zz];simp only[e0,es,EuclideanSpace.single_apply,h9,↓reduceIte,zero_sub];linarith[show 0<=1/sqrt 2*(c/2) by positivity]
    . rw[real_inner_smul_right,zz];simp[e0,es,EuclideanSpace.single_apply,h9]
   rw[max_eq_left h5,mul_zero,zero_smul,sub_zero]
 rw[zy _ _ _ le_rfl (show m+2*r.1+2+(2*m - 2*r.1 - 2)<=3*m by omega) (by omega),h7 (2*m - 2*r.1 - 2) (by omega)];ext i;simp[c,e0,es,EuclideanSpace.single_apply];split_ifs<;>ring
def theoremB2_halfspace_refutation_stmt : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
    let t := 3 * m; let a := b2Normal m; let x₁ := b2Init m; let x_end := projRun a x₁ none t le_rfl
    let S := ∑ r : Fin t, (projRun a x₁ (some r) t le_rfl - x_end)
    (∀ s : Fin t, ‖a s‖ = 1) ∧
    (∀ s x, HasFDerivAt (halfSpaceLoss 1 (a s)) (innerSL ℝ (halfSpaceGrad 1 (a s) x)) x) ∧
    (∀ s x y, ‖halfSpaceGrad 1 (a s) y - halfSpaceGrad 1 (a s) x‖ ≤ 1 * ‖y - x‖) ∧
    (∀ s x y, halfSpaceLoss 1 (a s) x + ⟪halfSpaceGrad 1 (a s) x, y - x⟫ ≤ halfSpaceLoss 1 (a s) y) ∧
    (∀ s, halfSpaceLoss 1 (a s) 0 = 0 ∧ halfSpaceGrad 1 (a s) 0 = 0) ∧
    ‖x₁‖ ^ 2 = 1 ∧ x_end = 0 ∧ ‖S‖ ^ 2 = (m : ℝ) / 4 ∧ ‖S‖ ^ 2 = ((t : ℝ) / 12) * ‖x₁ - 0‖ ^ 2 ∧ (5 ≤ m → 1 < ‖S‖ ^ 2)
theorem theoremB2_halfspace_refutation : theoremB2_halfspace_refutation_stmt := by
 intro m hm;have h1:(0:ℝ)<m:=(by positivity);have h8:(projRun (b2Normal m) (b2Init m)) none m (by omega)=0:=by rw[zC hm none m le_rfl];exact sum_eq_zero λ r _=>by rw[if_neg (by simp[Nat.not_le.mpr r.isLt])]
 have h2:(projRun (b2Normal m) (b2Init m)) none (3*m) le_rfl=0:=by rw[zy _ _ _ le_rfl (show m+2*m<=3*m by omega) (by omega)];exact zD none h8 (2*m) (by omega)
 have h5:∀ s:Fin (3*m),m<=s.1->(projRun (b2Normal m) (b2Init m)) (some s) (3*m) le_rfl=0:=λ s hs=>by
  have h7:(projRun (b2Normal m) (b2Init m)) (some s) m (by omega)=0:=by rw[zC hm (some s) m le_rfl];exact sum_eq_zero λ r _=>by rw[if_neg (by push_neg;refine ⟨r.isLt,λ h=>?_⟩;have:=congrArg (λ o=>o.map Fin.val) h;simp at this;omega)]
  rw[zy _ _ _ le_rfl (show m+2*m<=3*m by omega) (by omega)];exact zD (some s) h7 (2*m) (by omega)
 have h3:∑ r:Fin (3*m),((projRun (b2Normal m) (b2Init m)) (some r) (3*m) le_rfl - (projRun (b2Normal m) (b2Init m)) none (3*m) le_rfl)=es (0:Fin (m+1)) (sqrt (m:ℝ)/2):=by
  rw[h2];simp_rw [sub_zero];have h4:∑ r:Fin (3*m),(projRun (b2Normal m) (b2Init m)) (some r) (3*m) le_rfl=∑ r:Fin m,(projRun (b2Normal m) (b2Init m)) (some ⟨r.1,(by omega)⟩) (3*m) le_rfl:=by
   have hf:∑ r:Fin (3*m),(projRun (b2Normal m) (b2Init m)) (some r) (3*m) le_rfl=∑ r∈univ.filter (λ s:Fin (3*m)=>s.1<m),(projRun (b2Normal m) (b2Init m)) (some r) (3*m) le_rfl:=
    (sum_subset (filter_subset _ _) λ s _ hs=>h5 s (by simp only [mem_filter,mem_univ,true_and,not_lt] at hs;exact hs)).symm
   rw[hf];symm;exact sum_bij (λ (r:Fin m) _=>(⟨r.1,(by omega)⟩ : Fin (3*m))) (λ r _=>by simp[r.isLt])
    (λ a _ b _ h=>by dsimp only at h;exact Fin.ext (congrArg (Fin.val (n:=3*m)) h))
    (λ s hs=>by simp only [mem_filter,mem_univ,true_and] at hs;exact ⟨⟨s.1,hs⟩,mem_univ _,by ext;rfl⟩) (λ _ _=>rfl)
  rw[h4];simp_rw [zE hm];ext i;rw[qe,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];simp only[es,EuclideanSpace.single_apply];split_ifs
  . have:=mul_self_sqrt h1.le;have:=(sqrt_pos.mpr h1).ne';field_simp;linarith
  . ring
 have h0:‖∑ r:Fin (3*m),((projRun (b2Normal m) (b2Init m)) (some r) (3*m) le_rfl - (projRun (b2Normal m) (b2Init m)) none (3*m) le_rfl)‖^2=(m:ℝ)/4:=by
  rw[h3,EuclideanSpace.norm_sq_eq,sum_eq_single (0:Fin (m+1)) (λ b _ h=>by simp[es,EuclideanSpace.single_apply,h]) (λ h=>absurd (mem_univ _) h)]
  simp only[es,EuclideanSpace.single_apply,↓reduceIte,Real.norm_eq_abs,sq_abs,div_pow,sq_sqrt h1.le];norm_num
 have h6:=zA hm;exact ⟨zB m,λ s x=>zl 1 _ x,λ s x y=>zm zero_le_one (zB m s) x y,
  λ s x y=>zn zero_le_one _ x y,λ s=>zo 1 _,h6,h2,h0,
  by rw[h0,sub_zero,h6,mul_one];push_cast;ring,λ hm5=>by rw[h0];linarith[show (5:ℝ)<=m by exact_mod_cast hm5]⟩
def theoremB2_2d_t2_witness_stmt : Prop :=
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let a₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / sqrt 2) + EuclideanSpace.single 1 (1 / sqrt 2)
  let a₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (cos (3 * Real.pi / 8)) + EuclideanSpace.single 1 (-sin (3 * Real.pi / 8))
  let x₂ := projStep a₁ x₁; let x₃ := projStep a₂ x₂; let y₁ := projStep a₂ x₁
  ‖a₁‖ = 1 ∧ ‖a₂‖ = 1 ∧ ‖x₁‖ ^ 2 = 1 ∧ (‖y₁‖ ^ 2 - ‖x₃‖ ^ 2) + (‖x₂‖ ^ 2 - ‖x₃‖ ^ 2) = (1 + sqrt 2) / 2 ∧ 1 < (1 + sqrt 2) / 2
theorem theoremB2_2d_t2_witness : theoremB2_2d_t2_witness_stmt := by
 dsimp only [theoremB2_2d_t2_witness_stmt];set b:E2:=es 0 1;set a₁ : E2:=es 0 (1/sqrt 2)+es 1 (1/sqrt 2);set a₂ : E2:=es 0 (cos (3*Real.pi/8))+es 1 (-sin (3*Real.pi/8))
 have h0:sqrt 2^2=2:=sq_sqrt (by norm_num);have hg:‖a₁‖=1:=by
  have:‖a₁‖^2=1:=by rw[EuclideanSpace.norm_sq_eq,Fin.sum_univ_two];simp only[a₁,es,PiLp.add_apply,EuclideanSpace.single_apply,Fin.isValue];norm_num [div_pow,h0]
  nlinarith[norm_nonneg a₁]
 have he:‖a₂‖=1:=by
  have:‖a₂‖^2=1:=by rw[EuclideanSpace.norm_sq_eq,Fin.sum_univ_two];simp only[a₂,es,PiLp.add_apply,EuclideanSpace.single_apply,Fin.isValue];norm_num [cos_sq_add_sin_sq]
  nlinarith[norm_nonneg a₂]
 have h7:‖b‖^2=1:=by rw[EuclideanSpace.norm_sq_eq,Fin.sum_univ_two];simp[b,es,EuclideanSpace.single_apply]
 have hj:0<cos (3*Real.pi/8):=cos_pos_of_mem_Ioo ⟨by linarith[Real.pi_pos],by linarith[Real.pi_pos]⟩;have hk:0<sin (3*Real.pi/8):=sin_pos_of_pos_of_lt_pi (by linarith[Real.pi_pos]) (by linarith[Real.pi_pos]);have h9:∀ a x:E2,‖a‖=1->0<=⟪a,x⟫->‖projStep a x‖^2=‖x‖^2 - ⟪a,x⟫^2:=λ a x ha hax=>by
  unfold projStep halfSpaceGrad;rw[one_mul,max_eq_right hax,q8,real_inner_smul_right,real_inner_comm x a,norm_smul,ha,mul_one,Real.norm_eq_abs,sq_abs];ring
 have hd:⟪a₁,b⟫=1/sqrt 2:=by rw[PiLp.inner_apply,Fin.sum_univ_two];simp[a₁,b,es,EuclideanSpace.single_apply]
 have hh:projStep a₁ b=es (0:Fin 2) (1/2)+es (1:Fin 2) (-1/2):=by
  unfold projStep halfSpaceGrad;rw[one_mul,hd,max_eq_right (by positivity)];have hi:(sqrt 2)⁻¹^2=(1/2:ℝ):=by rw[inv_pow,h0];norm_num
  ext i;fin_cases i<;>simp[a₁,b,es,EuclideanSpace.single_apply]<;>linarith[hi]
 have h3:‖projStep a₁ b‖^2=1/2:=by rw[h9 a₁ b hg (by rw[hd];positivity),h7,hd,div_pow,one_pow,h0];norm_num
 have h5:⟪a₂,b⟫=cos (3*Real.pi/8):=by rw[PiLp.inner_apply,Fin.sum_univ_two];simp[a₂,b,es,EuclideanSpace.single_apply]
 have h4:⟪a₂,projStep a₁ b⟫=(cos (3*Real.pi/8)+sin (3*Real.pi/8))/2:=by rw[hh,PiLp.inner_apply,Fin.sum_univ_two];simp[a₂,es,EuclideanSpace.single_apply];ring
 have hb:‖projStep a₂ b‖^2=sin (3*Real.pi/8)^2:=by rw[h9 a₂ b he (by rw[h5];exact hj.le),h7,h5];linarith[sin_sq_add_cos_sq (3*Real.pi/8)]
 have hc:‖projStep a₂ (projStep a₁ b)‖^2=1/2 - ((cos (3*Real.pi/8)+sin (3*Real.pi/8))/2)^2:=by rw[h9 a₂ _ he (by rw[h4];linarith),h3,h4]
 have h6:2*(3*Real.pi/8)=3*Real.pi/4:=(by ring);have h2:3*Real.pi/4=Real.pi - Real.pi/4:=(by ring);have hf:2*sin (3*Real.pi/8)*cos (3*Real.pi/8)=sqrt 2/2:=by have h:=sin_two_mul (3*Real.pi/8);rw[h6,h2,sin_pi_sub,sin_pi_div_four] at h;linarith
 have h8:sin (3*Real.pi/8)^2=(2+sqrt 2)/4:=by have h:=cos_two_mul' (3*Real.pi/8);rw[h6,h2,cos_pi_sub,cos_pi_div_four] at h;linarith[sin_sq_add_cos_sq (3*Real.pi/8)]
 have h1:(cos (3*Real.pi/8)+sin (3*Real.pi/8))^2=1+sqrt 2/2:=by linarith[sin_sq_add_cos_sq (3*Real.pi/8),hf]
 have hl:(1:ℝ)<sqrt 2:=by rw[<- sqrt_one];exact sqrt_lt_sqrt (by norm_num) (by norm_num)
 refine ⟨hg,he,h7,?_,(by linarith)⟩;rw[hb,hc,h3,h8,div_pow,h1];ring
noncomputable def b3C (β η : ℝ) : ℝ := 3 / (β * η)
noncomputable def b3Alpha (β η : ℝ) : ℝ := sqrt (3 / (2 * (b3C β η ^ 3 + 6)))
noncomputable def b3U (β η : ℝ) (T s : ℕ) : ℝ := b3C β η + log ((T : ℝ) / ((T + 1 - s : ℕ) : ℝ))
noncomputable def b3Sigma (β η R : ℝ) (T s : ℕ) : ℝ := (b3Alpha β η * R / (η * sqrt (T : ℝ))) * b3U β η T s
noncomputable def b3V (β η R : ℝ) (T s : ℕ) : ℝ := (b3Alpha β η ^ 2 * R ^ 2 / (6 * η * (T : ℝ))) * (b3U β η T s) ^ 3

lemma zF (F f:ℝ->ℝ) {n:ℕ} (hn:1<=n) (hd:∀ x∈Set.Icc (1:ℝ) (n:ℝ),HasDerivAt F (f x) x) (ha:AntitoneOn f (Set.Icc (1:ℝ) (n:ℝ))) (hb:f 1<=F 1) : ∑ k∈Icc 1 n,f (k:ℝ)<=F (n:ℝ):=by
 obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le' hn;clear hn;induction m with
 | zero=>simpa using hb
 | succ k ih=>
  have h0:Set.Icc (1:ℝ) ((k+1:ℕ):ℝ) ⊆ Set.Icc (1:ℝ) ((k+2:ℕ):ℝ):=Set.Icc_subset_Icc_right (q2 (Nat.le_succ (k+1)));have h5:=ih (λ x hx=>hd x (h0 hx)) (ha.mono h0);have h4:∑ j∈Icc 1 (k+2),f (j:ℝ)=(∑ j∈Icc 1 (k+1),f (j:ℝ))+f ((k+2:ℕ):ℝ):=by rw[show k+2=(k+1)+1 from rfl,sum_Icc_succ_top (by omega)]
  have h2:Set.Icc ((k+1:ℕ):ℝ) ((k+2:ℕ):ℝ) ⊆ Set.Icc (1:ℝ) ((k+2:ℕ):ℝ):=Set.Icc_subset_Icc_left (by exact_mod_cast (show 1<=k+1 by omega));obtain ⟨ξ,h1,h3⟩:=exists_hasDerivAt_eq_slope F f (by exact_mod_cast Nat.lt_succ_self (k+1)) (λ x hx=>(hd x (h2 hx)).continuousAt.continuousWithinAt) (λ x hx=>hd x (h2 ⟨hx.1.le,hx.2.le⟩));rw[show ((k+2:ℕ):ℝ) - ((k+1:ℕ):ℝ)=1 by push_cast;ring,div_one] at h3;linarith[ha (h2 ⟨h1.1.le,h1.2.le⟩) ⟨by exact_mod_cast (show 1<=k+2 by omega),le_rfl⟩ h1.2.le]
lemma zG (A x:ℝ) (hA:0<A) (hx:0<x):HasDerivAt (λ t:ℝ=>log (A/t)) (-(1/x)) x:=by
 have h1:HasDerivAt (λ t:ℝ=>A/t) (-(A/x^2)) x:=by rw[show (λ t:ℝ=>A/t)=(λ t=>A*t⁻¹) by ext t;ring];convert (hasDerivAt_inv hx.ne').const_mul A using 1;ring
 convert h1.log (div_ne_zero hA.ne' hx.ne') using 1;field_simp
lemma zH (T s:ℕ) (f:ℕ->ℝ):∑ t∈Icc s T,f (T+1 - t)=∑ k∈Icc 1 (T+1 - s),f k:= sum_bij (λ t _=>T+1 - t) (λ t ht=>by simp only [mem_Icc] at ht ⊢;omega) (λ a ha b hb h=>by dsimp only at h;simp only [mem_Icc] at ha hb;omega) (λ k hk=>⟨T+1 - k,by simp only [mem_Icc] at hk ⊢;omega,by dsimp only;simp only [mem_Icc] at hk;omega⟩) (λ _ _=>rfl)
lemma zI (β η R:ℝ) (T s:ℕ) (hT:1<=T):(b3Sigma β η R T s)^2=(b3Alpha β η^2*R^2/(η^2*(T:ℝ)))*(b3U β η T s)^2:=by
 have:(0:ℝ)<T:=q0 (by omega);unfold b3Sigma;rw[mul_pow,div_pow,mul_pow,mul_pow,sq_sqrt this.le]
lemma zJ (T:ℕ) (hT:1<=T):∑ k∈Icc 1 T,(log ((T:ℝ)/(k:ℝ)))^3<=6*(T:ℝ):=by
 have h0:(0:ℝ)<T:=(by positivity);let L:ℝ->ℝ:=λ x=>log ((T:ℝ)/x);let F:ℝ->ℝ:=λ x=>x*(L x^3+3*L x^2+6*L x+6);rw[<- show F (T:ℝ)=6*T by simp[F,L,div_self h0.ne'];ring];refine zF F (λ x=>L x^3) hT (λ x hx=>?_) (λ a ha b hb hab=>?_) (by have:0<=L 1:=log_nonneg (by simp;exact_mod_cast hT);dsimp[F];nlinarith)
 . have hL:=zG T x h0 (by linarith[hx.1])
   have hP:HasDerivAt (λ t=>L t^3+3*L t^2+6*L t+6) ((3*L x^2+6*L x+6)*(-(1/x))) x:=by convert (((hL.pow 3).add ((hL.pow 2).const_mul 3)).add (hL.const_mul 6)).add_const 6 using 1;ring
   have:0<x:=by linarith[hx.1]
   convert (hasDerivAt_id' x).mul hP using 1;field_simp;ring
 . exact pl (log_nonneg ((one_le_div (by linarith[hb.1])).mpr hb.2)) (log_le_log (div_pos h0 (by linarith[hb.1])) (dl h0.le (by linarith[ha.1]) hab)) 3
lemma zK (T:ℕ) (hT:1<=T):∑ k∈Icc 1 T,(log ((T:ℝ)/(k:ℝ)))^2<=2*(T:ℝ):=by
 have h0:(0:ℝ)<T:=(by positivity);let L:ℝ->ℝ:=λ x=>log ((T:ℝ)/x);let F:ℝ->ℝ:=λ x=>x*(L x^2+2*L x+2);rw[<- show F (T:ℝ)=2*T by simp[F,L,div_self h0.ne'];ring];refine zF F (λ x=>L x^2) hT (λ x hx=>?_) (λ a ha b hb hab=>?_) (by have:0<=L 1:=log_nonneg (by simp;exact_mod_cast hT);dsimp[F];linarith)
 . have hL:=zG T x h0 (by linarith[hx.1])
   have hP:HasDerivAt (λ t=>L t^2+2*L t+2) ((2*L x+2)*(-(1/x))) x:=by convert ((hL.pow 2).add (hL.const_mul 2)).add_const 2 using 1;ring
   have:0<x:=by linarith[hx.1]
   convert (hasDerivAt_id' x).mul hP using 1;field_simp;ring
 . exact pl (log_nonneg ((one_le_div (by linarith[hb.1])).mpr hb.2)) (log_le_log (div_pos h0 (by linarith[hb.1])) (dl h0.le (by linarith[ha.1]) hab)) 2
lemma zL (h:ℕ) (hh:1<=h):∑ k∈Icc 1 h,(log (1+(h:ℝ)/(k:ℝ)))^2<=3*(h:ℝ):=by
 have h1:(0:ℝ)<h:=(by positivity);let L:ℝ->ℝ:=λ x=>log ((h:ℝ)/x);let f:ℝ->ℝ:=λ x=>(L x+x/h)^2;let M:ℝ->ℝ:=λ x=>x*(L x^2+2*L x+2)+(x^2/h)*(L x+1/2)+x^3/(3*(h:ℝ)^2);have h8:∀ k∈Icc 1 h,(log (1+(h:ℝ)/k))^2<=f k:=λ k hk=>by
  have h4:=q0 (show 0<k by have:=(mem_Icc.mp hk).1;omega);exact pl (log_nonneg (by linarith[div_pos h1 h4])) (by rw[show 1+(h:ℝ)/k=(h/k)*(1+k/h) by field_simp;ring,log_mul (div_pos h1 h4).ne' (by positivity)];linarith[log_le_sub_one_of_pos (show (0:ℝ)<1+k/h by positivity)]) 2
 have h0:∑ k∈Icc 1 h,f k<=M h:=by
  refine zF M f hh (λ x hx=>?_) (λ a ha b hb hab=>?_) ?_
  . have h7:0<x:=by linarith[hx.1]
    have hL:=zG h x h1 h7;have he:HasDerivAt (λ t=>t*(L t^2+2*L t+2)) (L x^2) x:=by convert (hasDerivAt_id' x).mul (by convert ((hL.pow 2).add (hL.const_mul 2)).add_const 2 using 1;ring:HasDerivAt (λ t=>L t^2+2*L t+2) ((2*L x+2)*(-(1/x))) x) using 1;field_simp;ring
    have hd:HasDerivAt (λ t=>(t^2/h)*(L t+1/2)) (2*(x/h)*L x) x:=by convert (by convert (hasDerivAt_pow 2 x).div_const (h:ℝ) using 1;ring:HasDerivAt (λ t:ℝ=>t^2/h) (2*x/h) x).mul (hL.add_const (1/2)) using 1;field_simp;ring
    have hc:HasDerivAt (λ t=>t^3/(3*(h:ℝ)^2)) ((x/h)^2) x:=by convert (hasDerivAt_pow 3 x).div_const (3*(h:ℝ)^2) using 1;field_simp;ring
    convert (he.add hd).add hc using 1;dsimp[f];ring
  . have h2:∀ x∈Set.Icc (1:ℝ) h,HasDerivAt (λ t=>L t+t/h) (-(1/x)+1/h) x:=λ x hx=>(zG h x h1 (by linarith[hx.1])).add (by simpa using (hasDerivAt_id' x).div_const (h:ℝ))
    have h3:=antitoneOn_of_deriv_nonpos (convex_Icc 1 (h:ℝ)) (λ x hx=>(h2 x hx).continuousAt.continuousWithinAt) (λ x hx=>(h2 x (interior_subset hx)).differentiableAt.differentiableWithinAt) λ x hx=>by
      rw[interior_Icc] at hx;rw[(h2 x ⟨hx.1.le,hx.2.le⟩).deriv];linarith[one_div_le_one_div_of_le (by linarith[hx.1]) hx.2.le]
    have h6:0<b:=by linarith[hb.1]
    exact pl (add_nonneg (log_nonneg ((one_le_div h6).mpr hb.2)) (div_nonneg h6.le h1.le)) (h3 ha hb hab) 2
  . have hf:0<=L 1:=log_nonneg (by simp;exact_mod_cast hh)
    have h9:1/(h:ℝ)<=1:=(div_le_one h1).mpr (by exact_mod_cast hh);have h5:1/(h:ℝ)^2<=1:=by rw[div_le_one (sq_pos_of_pos h1)];nlinarith[show (1:ℝ)<=h by exact_mod_cast hh]
    have:M 1 - f 1=(2 - 1/h)*L 1+2+1/(2*h) - (2/3)*(1/(h:ℝ)^2):=by dsimp[M,f];field_simp;ring
    linarith[mul_nonneg (by linarith:0<=2 - 1/(h:ℝ)) hf,show (0:ℝ)<=1/(2*(h:ℝ)) by positivity]
 have hg:M h=(17/6:ℝ)*h:=by dsimp[M,L];rw[div_self h1.ne',log_one];field_simp;ring
 exact (sum_le_sum h8).trans (h0.trans (by linarith))
def theoremB3_lemma9_sum_stmt : Prop :=
  ∀ (β η R : ℝ) (T : ℕ), 0 < β → 0 < η → β * η < 2 → 0 < R → 2 ≤ T →
    ∑ s ∈ Icc 1 T, b3V β η R T s ≤ R ^ 2 / η ∧ R ^ 2 / η < 2 * R ^ 2 / (η * (2 - β * η))
theorem theoremB3_lemma9_sum : theoremB3_lemma9_sum_stmt := by
 intro b e R T h7 h5 h6 hR hT;have he:(0:ℝ)<T:=(by positivity);set c:=b3C b e;have hc:0<c:=div_pos (by norm_num) (by positivity);have h3:b3Alpha b e^2=3/(2*(c^3+6)):=sq_sqrt (by positivity);have h0:∑ s∈Icc 1 T,(b3U b e T s)^3<=(4*c^3+24)*(T:ℝ):=by
  have h8:∀ s∈Icc 1 T,(b3U b e T s)^3<=4*c^3+4*(log ((T:ℝ)/((T+1 - s:ℕ):ℝ)))^3:=λ s hs=>by
   have hd:=(mem_Icc.mp hs).1;have hb:=(mem_Icc.mp hs).2;have h9:(0:ℝ)<((T+1 - s:ℕ):ℝ):=q0 (by omega);have hL:0<=log ((T:ℝ)/((T+1 - s:ℕ):ℝ)):=log_nonneg ((one_le_div h9).mpr (q2 (by omega)));dsimp[b3U];nlinarith[sq_nonneg (c - log ((T:ℝ)/((T+1 - s:ℕ):ℝ)))]
  have h4:∑ s∈Icc 1 T,(log ((T:ℝ)/((T+1 - s:ℕ):ℝ)))^3=∑ k∈Icc 1 T,(log ((T:ℝ)/(k:ℝ)))^3:=by simpa using zH T 1 (λ k=>(log ((T:ℝ)/(k:ℝ)))^3)
  calc _<=∑ s∈Icc 1 T,(4*c^3+4*(log ((T:ℝ)/((T+1 - s:ℕ):ℝ)))^3):=sum_le_sum h8
    _=4*c^3*T+4*∑ k∈Icc 1 T,(log ((T:ℝ)/(k:ℝ)))^3:=by rw[sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,<- mul_sum,h4];ring
    _<=(4*c^3+24)*T:=by linarith[zJ T (by omega)]
 constructor
 . unfold b3V;rw[<- mul_sum];have h1:=ml h0 (by positivity:0<=b3Alpha b e^2*R^2/(6*e*T))
   have h2:b3Alpha b e^2*R^2/(6*e*T)*((4*c^3+24)*T)=R^2/e:=by
    rw[h3];have:c^3+6≠0:=(by positivity);field_simp;ring
   linarith
 . have ha:0<2 - b*e:=(by linarith)
   rw[div_lt_div_iff₀ h5 (by positivity)];linarith[mul_lt_mul_of_pos_left (show e*(2 - b*e)<2*e by nlinarith[mul_pos h7 h5]) (sq_pos_of_pos hR)]
def theoremB3_lemma12_pointwise_stmt : Prop :=
  ∀ (β η R : ℝ) (T s : ℕ), 0 < β → 0 < η → β * η < 2 → 0 < R → 2 ≤ T →
    s ∈ Icc 1 T → (b3Sigma β η R T s) ^ 2 ≤ 2 * β * b3V β η R T s
theorem theoremB3_lemma12_pointwise : theoremB3_lemma12_pointwise_stmt := by
 intro b e R T s h2 h1 _ hR hT hs;have h4:=(mem_Icc.mp hs).1;have h3:=(mem_Icc.mp hs).2;have h5:(0:ℝ)<T:=(by positivity);have h0:(0:ℝ)<((T+1 - s:ℕ):ℝ):=q0 (by omega);have hL:0<=log ((T:ℝ)/((T+1 - s:ℕ):ℝ)):=log_nonneg ((one_le_div h0).mpr (q2 (by omega)));have hu:1<=(b*e/3)*b3U b e T s:=by
  have:=ml (show 3/(b*e)<=b3U b e T s by dsimp[b3U,b3C];linarith) (by positivity:0<=b*e/3)
  have:b*e/3*(3/(b*e))=1:=(by field_simp)
  linarith
 rw[show 2*b*b3V b e R T s=((b*e/3)*b3U b e T s)*(b3Sigma b e R T s)^2 by rw[zI b e R T s (by omega)];unfold b3V;field_simp;ring];exact le_mul_of_one_le_left (sq_nonneg _) hu
def theoremB3_eq6_discrete_stmt : Prop :=
  ∀ (β η R : ℝ) (T s : ℕ), 0 < β → 0 < η → β * η < 2 → 0 < R → 2 ≤ T →
    s ∈ Icc 1 T → ∑ t ∈ Icc s T, (b3V β η R T t - b3V β η R T s) ≤ (η / 2) * ∑ t ∈ Icc s T, (b3Sigma β η R T t) ^ 2
theorem theoremB3_eq6_discrete : theoremB3_eq6_discrete_stmt := by
 intro d e R T s hu ht _ hR hT hs;have hw:=(mem_Icc.mp hs).1;have hv:=(mem_Icc.mp hs).2;have ha:(0:ℝ)<T:=(by positivity);set c:=b3C d e;have hc:0<c:=div_pos (by norm_num) (by positivity);set m:=T+1 - s;have hn:1<=m:=(by omega);have hy:m<=T:=(by omega);let g:ℝ->ℝ:=λ x=>c+log ((T:ℝ)/x);have h9:∑ k∈Icc 1 m,(g (k:ℝ)^3 - g (m:ℝ)^3)<=3*∑ k∈Icc 1 m,g (k:ℝ)^2:=by
  let H:ℝ->ℝ:=λ x=>x*(g x^3 - g (m:ℝ)^3);have hj:∀ x∈Set.Icc (1:ℝ) (m:ℝ),HasDerivAt H ((g x^3 - g (m:ℝ)^3) - 3*g x^2) x:=λ x hx=>by
   have hl:0<x:=by linarith[hx.1]
   have hg:=(zG T x ha hl).const_add c;have hq:HasDerivAt (λ t=>g t^3 - g (m:ℝ)^3) (3*g x^2*(-(1/x))) x:=by convert (hg.pow 3).sub_const (g (m:ℝ)^3) using 1
   convert (hasDerivAt_id' x).mul hq using 1;field_simp;ring
  have h6:∀ k∈Icc 1 (m - 1),(g ((k+1:ℕ):ℝ)^3 - g (m:ℝ)^3) - 3*g (k:ℝ)^2<=H ((k+1:ℕ):ℝ) - H (k:ℝ):=λ k hk=>by
   have hp:=(mem_Icc.mp hk).1;have hA:=(mem_Icc.mp hk).2;have h5:Set.Icc (k:ℝ) ((k+1:ℕ):ℝ) ⊆ Set.Icc (1:ℝ) (m:ℝ):=Set.Icc_subset_Icc (by exact_mod_cast hp) (q2 (by omega));obtain ⟨ξ,he,hm⟩:=exists_hasDerivAt_eq_slope H (λ x=>(g x^3 - g (m:ℝ)^3) - 3*g x^2) (by exact_mod_cast Nat.lt_succ_self k) (λ x hx=>(hj x (h5 hx)).continuousAt.continuousWithinAt) (λ x hx=>hj x (h5 ⟨hx.1.le,hx.2.le⟩));rw[show ((k+1:ℕ):ℝ) - (k:ℝ)=1 by push_cast;ring,div_one] at hm;have ho:(0:ℝ)<k:=q0 (by omega);have h2:0<ξ:=by linarith[he.1]
   have h8:(0:ℝ)<((k+1:ℕ):ℝ):=(by positivity);have h0:0<=g ((k+1:ℕ):ℝ):=add_nonneg hc.le (log_nonneg ((one_le_div h8).mpr (q2 (by omega))));have hi:g ((k+1:ℕ):ℝ)<=g ξ:=add_le_add_left (log_le_log (div_pos ha h8) (dl ha.le h2 he.2.le)) c;have hr:g ξ<=g (k:ℝ):=add_le_add_left (log_le_log (div_pos ha h2) (dl ha.le ho he.1.le)) c;linarith[pl h0 hi 3,pl (h0.trans hi) hr 2]
  have h3:∑ k∈Icc 1 (m - 1),(H ((k+1:ℕ):ℝ) - H (k:ℝ))=-H 1:=by
   rcases eq_or_lt_of_le hn with h7 | hz
   . rw[show m - 1=0 by omega];simp[H,<- h7]
   . have h1:=qc (λ k=>H (k:ℝ)) 1 (m - 1) (by omega);dsimp only at h1;rw[show m - 1+1=m by omega,show H (m:ℝ)=0 by simp[H]] at h1;simpa using h1
  have h4:=(sum_le_sum h6).trans_eq h3;rw[sum_sub_distrib,<- mul_sum] at h4;have hf:(g 1^3 - g (m:ℝ)^3)+∑ k∈Icc 1 (m - 1),(g ((k+1:ℕ):ℝ)^3 - g (m:ℝ)^3)=∑ k∈Icc 1 m,(g (k:ℝ)^3 - g (m:ℝ)^3):=by
   have hh:∑ k∈Icc 1 (m - 1),(g ((k+1:ℕ):ℝ)^3 - g (m:ℝ)^3)=∑ k∈Icc 2 m,(g (k:ℝ)^3 - g (m:ℝ)^3):=
    sum_bij (λ k _=>k+1) (λ k hk=>by simp only [mem_Icc] at hk ⊢;omega) (λ a _ b _ h=>by dsimp at h;omega) (λ k hk=>⟨k - 1,by simp only [mem_Icc] at hk ⊢;omega,by dsimp;simp only [mem_Icc] at hk;omega⟩) (λ _ _=>rfl)
   rw[hh,show (g 1^3 - g (m:ℝ)^3)+∑ k∈Icc 2 m,(g (k:ℝ)^3 - g (m:ℝ)^3)=∑ k∈insert 1 (Icc 2 m),(g (k:ℝ)^3 - g (m:ℝ)^3) by rw[sum_insert (show 1 ∉ Icc 2 m by simp)];simp];congr 1;ext k;simp only[mem_insert,mem_Icc];omega
  have hd:∑ k∈Icc 1 (m - 1),g (k:ℝ)^2<=∑ k∈Icc 1 m,g (k:ℝ)^2:=sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.sub_le m 1)) (λ _ _ _=>sq_nonneg _);have hB:H 1=g 1^3 - g (m:ℝ)^3:=by simp[H]
  linarith
 have hL:∑ t∈Icc s T,(b3V d e R T t - b3V d e R T s)=(b3Alpha d e^2*R^2/(6*e*T))*∑ t∈Icc s T,((b3U d e T t)^3 - (b3U d e T s)^3):=by rw[mul_sum];exact sum_congr rfl λ t _=>by unfold b3V;ring
 have hb:(e/2)*∑ t∈Icc s T,(b3Sigma d e R T t)^2=(b3Alpha d e^2*R^2/(6*e*T))*(3*∑ t∈Icc s T,(b3U d e T t)^2):=by simp_rw [zI d e R T _ (by omega),<- mul_sum];field_simp;ring
 rw[hL,hb]; change _ * (∑ t ∈ Icc s T, (g ((T+1-t:ℕ):ℝ)^3 - g (m:ℝ)^3)) ≤ _ * (3 * ∑ t ∈ Icc s T, g ((T+1-t:ℕ):ℝ)^2); rw[zH T s (λ k=>g (k:ℝ)^3 - g (m:ℝ)^3),zH T s (λ k=>g (k:ℝ)^2)];exact ml h9 (by positivity)
def theoremB3_multiscale_h_half_stmt : Prop :=
  ∀ (β η R : ℝ) (T t : ℕ), 0 < β → 0 < η → β * η < 2 → 0 < R → 2 ≤ T → t ∈ Icc 1 T →
    let c := b3C β η; let α := b3Alpha β η
    (1 / (t : ℝ)) * ∑ s ∈ Icc 1 t, (b3Sigma β η R T s) ^ 2 ≤ 2 * (c ^ 2 + 2) * α ^ 2 * R ^ 2 / (η ^ 2 * T) ∧
    (∀ h : ℕ, 1 ≤ h → h < t → (1 / (h : ℝ)) * ∑ s ∈ Icc 1 (t - h), (b3Sigma β η R T (s + h) - b3Sigma β η R T s) ^ 2 ≤ 4 * α ^ 2 * R ^ 2 / (η ^ 2 * T))
theorem theoremB3_multiscale_h_half : theoremB3_multiscale_h_half_stmt := by
 intro d f R T t hC hB _ hR hT ht;have ho:=(mem_Icc.mp ht).1;have hf:=(mem_Icc.mp ht).2;have h6:(0:ℝ)<T:=(by positivity);have hu:=q0 (show 0<t by omega);set c:=b3C d f;set α:=b3Alpha d f;have hc:0<c:=div_pos (by norm_num) (by positivity);let u:=b3U d f T;have h7:∀ a b,1<=a->a<=b->b<=T->u a^2<=u b^2:=λ a b ha hab hb=>by
  have he:=q0 (show 0<T+1 - a by omega);have hm:=q0 (show 0<T+1 - b by omega);exact pl (add_nonneg hc.le (log_nonneg ((one_le_div he).mpr (q2 (by omega))))) (add_le_add_left (log_le_log (div_pos h6 he) (dl h6.le hm (q2 (by omega)))) c) 2
 constructor
 . have hn:(1/(t:ℝ))*∑ s∈Icc 1 t,u s^2<=(1/(T:ℝ))*∑ s∈Icc 1 T,u s^2:=by
    have hh:=q6 (λ s=>u s^2) ho hf;have hH:=(sum_le_sum λ s hs=>h7 s t (mem_Icc.mp hs).1 (mem_Icc.mp hs).2 hf).trans_eq (by rw[sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]);have hg:=(by rw[sum_const,Nat.card_Icc,show T+1 - (t+1)=T - t by omega,nsmul_eq_mul] : ((T - t:ℕ):ℝ)*u t^2=∑ _s∈Icc (t+1) T,u t^2).trans_le (sum_le_sum λ s hs=>h7 t s ho (by have:=(mem_Icc.mp hs).1;omega) (mem_Icc.mp hs).2);rw[q3 hf] at hg;rw[one_div_mul_eq_div,one_div_mul_eq_div,div_le_div_iff₀ hu h6,hh];nlinarith[q2 hf]
   have h4:∑ s∈Icc 1 T,u s^2<=2*(c^2+2)*T:=by
    have h5:∑ s∈Icc 1 T,(log ((T:ℝ)/(T+1 - s:ℕ)))^2=∑ k∈Icc 1 T,(log ((T:ℝ)/k))^2:=by simpa using zH T 1 (λ k=>(log ((T:ℝ)/k))^2)
    calc _<=∑ s∈Icc 1 T,(2*c^2+2*(log ((T:ℝ)/(T+1 - s:ℕ)))^2):=sum_le_sum λ s _=>by dsimp[u,b3U];nlinarith[sq_nonneg (c - log ((T:ℝ)/(T+1 - s:ℕ)))]
      _=2*c^2*T+2*∑ k∈Icc 1 T,(log ((T:ℝ)/k))^2:=by rw[sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,<- mul_sum,h5];ring
      _<=_:=by linarith[zK T (by omega)]
   simp_rw [zI d f R T _ (by omega),<- mul_sum];have h1:=hn.trans (show (1/(T:ℝ))*∑ s∈Icc 1 T,u s^2<=2*(c^2+2) by rw[one_div_mul_eq_div,div_le_iff₀ h6];exact h4)
   calc _=(α^2*R^2/(f^2*T))*((1/(t:ℝ))*∑ s∈Icc 1 t,u s^2):=(by ring)
     _<=_:=(ml h1 (by positivity)).trans_eq (by ring)
 . intro h hl hG;have hy:=q0 (show 0<h by omega)
   have hA:∀ s∈Icc 1 (t - h),u (s+h) - u s=log (1+(h:ℝ)/(T+1 - s - h:ℕ)):=λ s hs=>by
    have hE:=(mem_Icc.mp hs).1;have hD:=(mem_Icc.mp hs).2;have h1:=q0 (show 0<T+1 - (s+h) by omega);have h2:=q0 (show 0<T+1 - s by omega);have hq:T+1 - (s+h)=T+1 - s - h:=(by omega);have hz:((T+1 - s:ℕ):ℝ)/(T+1 - s - h:ℕ)=1+(h:ℝ)/(T+1 - s - h:ℕ):=by rw[show ((T+1 - s:ℕ):ℝ)=((T+1 - s - h:ℕ):ℝ)+h by exact_mod_cast (show T+1 - s=(T+1 - s - h)+h by omega),add_div,div_self (by rw[<- hq];exact h1.ne')]
    dsimp[u,b3U];rw[show b3C d f+log ((T:ℝ)/(T+1 - (s+h):ℕ)) - (b3C d f+log ((T:ℝ)/(T+1 - s:ℕ)))=log ((T:ℝ)/(T+1 - (s+h):ℕ)) - log ((T:ℝ)/(T+1 - s:ℕ)) by ring,<- log_div (div_pos h6 h1).ne' (div_pos h6 h2).ne',hq,<- hz];congr 1;field_simp
   have h3:∑ s∈Icc 1 (t - h),(u (s+h) - u s)^2<=4*h:=by
    have hi:∑ s∈Icc 1 (t - h),(u (s+h) - u s)^2=∑ k∈Icc (T+1 - t) (T - h),(log (1+(h:ℝ)/k))^2:=by
     rw[sum_congr rfl λ s hs=>by rw[hA s hs]]
     exact sum_bij (λ s _=>T+1 - s - h) (λ s hs=>by simp only [mem_Icc] at hs ⊢;omega) (λ a ha b hb h0=>by dsimp at h0;simp only [mem_Icc] at ha hb;omega) (λ k hk=>⟨T+1 - k - h,by simp only [mem_Icc] at hk ⊢;omega,by dsimp;simp only [mem_Icc] at hk;omega⟩) (λ _ _=>rfl)
    have h9:∑ k∈Icc (T+1 - t) (T - h),(log (1+(h:ℝ)/k))^2<=∑ k∈Icc 1 (T - h),(log (1+(h:ℝ)/k))^2:=sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by omega)) (λ _ _ _=>sq_nonneg _);refine (hi ▸ h9).trans ?_;by_cases hj:T - h<=h
    . exact ((sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hj) (λ _ _ _=>sq_nonneg _)).trans (zL h hl)).trans (by linarith)
    . push_neg at hj;have hh:=q6 (λ k=>(log (1+(h:ℝ)/k))^2) hl hj.le
      have hg:∑ k∈Icc (h+1) (T - h),(log (1+(h:ℝ)/k))^2<=h:=by
       have hw:∀ k∈Icc (h+1) (T - h),(log (1+(h:ℝ)/k))^2<=(h:ℝ)^2*(1/(k - 1:ℕ) - 1/(k:ℝ)):=λ k hk=>by
        have hF:=(mem_Icc.mp hk).1;have hp:=q0 (show 0<k by omega);have hx:=q0 (show 0<k - 1 by omega);have hv:=pl (log_nonneg (by linarith[div_pos hy hp])) (by linarith[log_le_sub_one_of_pos (show (0:ℝ)<1+h/k by positivity)] : log (1+(h:ℝ)/k)<=h/k) 2;have hr:((k - 1:ℕ):ℝ)=k - 1:=by rw[q3 (by omega),Nat.cast_one]
        have hd:1/((k - 1:ℕ):ℝ) - 1/(k:ℝ)=1/(((k - 1:ℕ):ℝ)*k):=by
         have:(k:ℝ) - 1≠0:=(by linarith)
         rw[hr];field_simp;ring
        refine hv.trans ?_;rw[hd,div_pow,div_eq_mul_inv,mul_one_div]
        exact ml (by rw[<- one_div,<- one_div];exact one_div_le_one_div_of_le (mul_pos hx hp) (by rw[hr];nlinarith)) (sq_nonneg _)
       have h8:∑ k∈Icc (h+1) (T - h),(1/((k - 1:ℕ):ℝ) - 1/k)=1/h - 1/(T - h:ℕ):=by
        have h1:=qc (λ k=>-(1/(k:ℝ))) h (T - h - 1) (by omega);have h5:∑ k∈Icc (h+1) (T - h),(1/((k - 1:ℕ):ℝ) - 1/k)=∑ k∈Icc h (T - h - 1),(-(1/(k+1:ℕ)) - -(1/(k:ℝ))):=
         sum_bij (λ k _=>k - 1) (λ k hk=>by simp only [mem_Icc] at hk ⊢;omega) (λ a ha b hb e=>by dsimp at e;simp only [mem_Icc] at ha hb;omega) (λ k hk=>⟨k+1,by simp only [mem_Icc] at hk ⊢;omega,by simp⟩) (λ k hk=>by simp only [mem_Icc] at hk;rw[show k - 1+1=k by omega];ring)
        rw[h5,h1,show T - h - 1+1=T - h by omega];ring
       calc _<=(h:ℝ)^2*∑ k∈Icc (h+1) (T - h),(1/((k - 1:ℕ):ℝ) - 1/k):=by rw[mul_sum];exact sum_le_sum hw
         _=(h:ℝ)^2*(1/h - 1/(T - h:ℕ)):=by rw[h8]
         _<=(h:ℝ)^2*(1/h):=ml (by linarith[show (0:ℝ)<=1/(T - h:ℕ) by positivity]) (sq_nonneg _)
         _=h:=(by field_simp)
      linarith[hh,zL h hl,hg]
   simp_rw [show ∀ s,(b3Sigma d f R T (s+h) - b3Sigma d f R T s)^2=(α^2*R^2/(f^2*T))*(u (s+h) - u s)^2 by intro s;unfold b3Sigma;rw[<- mul_sub,mul_pow,div_pow,mul_pow,mul_pow,sq_sqrt h6.le],<- mul_sum]
   calc _=(1/(h:ℝ))*(α^2*R^2/(f^2*T))*∑ s∈Icc 1 (t - h),(u (s+h) - u s)^2:=(by ring)
     _<=(1/(h:ℝ))*(α^2*R^2/(f^2*T))*(4*h):=ml h3 (by positivity)
     _=_:=(by field_simp)
def theoremB3_log_sharpness_stmt : Prop :=
  ∀ (β η R : ℝ) (T : ℕ), 0 < β → 0 < η → β * η < 2 → 0 < R → 2 ≤ T →
    let c := b3C β η; let α := b3Alpha β η
    (b3Sigma β η R T T) ^ 2 = (α ^ 2 * R ^ 2 / (η ^ 2 * T)) * (c + log (T : ℝ)) ^ 2 ∧
    b3V β η R T T = (α ^ 2 * R ^ 2 / (6 * η * T)) * (c + log (T : ℝ)) ^ 3 ∧
    let harm := (η / 2) * ((b3Sigma β η R T T) ^ 2 + ∑ t ∈ Icc 1 (T - 1), (b3Sigma β η R T t) ^ 2 / ((T - t : ℕ) : ℝ))
    (α ^ 2 * R ^ 2 / (6 * η * T)) * (log ((T : ℝ) / 2)) ^ 3 ≤ harm ∧
    harm ≤ (α ^ 2 * R ^ 2 / (6 * η * T)) * ((c + log (T : ℝ)) ^ 3 + 6 * (c + log (T : ℝ)) ^ 2)
theorem theoremB3_log_sharpness : theoremB3_log_sharpness_stmt := by
 intro d e R T hB hA _ hR hT;have h4:(0:ℝ)<T:=q0 (by omega);set c:=b3C d e;set α:=b3Alpha d e;have hc:0<c:=div_pos (by norm_num) (by positivity);let u:=b3U d e T;have hf:u T=c+log (T:ℝ):=by dsimp[u,b3U];simp[c,show T+1 - T=1 by omega]
 have h5:(e/2)*((b3Sigma d e R T T)^2+∑ t∈Icc 1 (T - 1),(b3Sigma d e R T t)^2/((T - t:ℕ):ℝ))=
     (α^2*R^2/(2*e*T))*((c+log (T:ℝ))^2+∑ m∈Icc 1 (T - 1),u (T - m)^2/(m:ℝ)):=by
  have hj:∑ t∈Icc 1 (T - 1),u t^2/((T - t:ℕ):ℝ)=∑ m∈Icc 1 (T - 1),u (T - m)^2/(m:ℝ):=
   sum_bij (λ t _=>T - t) (λ t ht=>by simp only [mem_Icc] at ht ⊢;omega) (λ a ha b hb h=>by dsimp at h;simp only [mem_Icc] at ha hb;omega) (λ m hm=>⟨T - m,by simp only [mem_Icc] at hm ⊢;omega,by dsimp;simp only [mem_Icc] at hm;omega⟩) (λ t ht=>by simp only [mem_Icc] at ht;rw[show T - (T - t)=t by omega])
  simp_rw [zI d e R T _ (by omega),mul_div_assoc,<- mul_sum,<- mul_add];dsimp only [u,α] at hf hj ⊢; rw[hf,hj];field_simp
 refine ⟨by rw[zI d e R T T (by omega)];exact congrArg _ (congrArg (.^2) hf),by unfold b3V;exact congrArg _ (congrArg (.^3) hf),?_,?_⟩
 . rw[h5]
   have hF:(log ((T:ℝ)/2))^3/3<=∑ m∈Icc 1 (T - 1),u (T - m)^2/(m:ℝ):=by
    by_cases hw:T=2
    . subst hw;simp only[Nat.cast_ofNat,div_self (by norm_num:(2:ℝ)≠0),log_one,zero_pow (by norm_num:3≠0),zero_div];exact sum_nonneg λ m _=>div_nonneg (sq_nonneg _) (q1 _)
    . let N:ℝ->ℝ:=λ x=>-(1/3:ℝ)*(log ((T:ℝ)/x))^3
      have hl:∀ x∈Set.Icc (2:ℝ) (T:ℝ),HasDerivAt N ((log ((T:ℝ)/x))^2/x) x:=λ x hx=>by convert ((zG T x h4 (by linarith[hx.1])).pow 3).const_mul (-(1/3:ℝ)) using 1;field_simp;ring
      have hn:∀ m∈Icc 1 (T - 2),N ((m+2:ℕ):ℝ) - N ((m+1:ℕ):ℝ)<=u (T - m)^2/(m:ℝ):=λ m hm=>by
       have hr:=(mem_Icc.mp hm).1;have hE:=(mem_Icc.mp hm).2;have h3:Set.Icc ((m+1:ℕ):ℝ) ((m+2:ℕ):ℝ) ⊆ Set.Icc (2:ℝ) (T:ℝ):=Set.Icc_subset_Icc (by exact_mod_cast (show 2<=m+1 by omega)) (q2 (by omega));obtain ⟨ξ,he,ho⟩:=exists_hasDerivAt_eq_slope N (λ x=>(log ((T:ℝ)/x))^2/x) (by exact_mod_cast Nat.lt_succ_self (m+1)) (λ x hx=>(hl x (h3 hx)).continuousAt.continuousWithinAt) (λ x hx=>hl x (h3 ⟨hx.1.le,hx.2.le⟩));rw[show ((m+2:ℕ):ℝ) - ((m+1:ℕ):ℝ)=1 by push_cast;ring,div_one] at ho;have h0:(0:ℝ)<((m+1:ℕ):ℝ):=(by positivity);have h6:0<ξ:=by linarith[he.1]
       have h8:(0:ℝ)<m:=q0 (by omega);have h9:0<=log ((T:ℝ)/ξ):=log_nonneg ((one_le_div h6).mpr (he.2.le.trans (q2 (by omega))));have hd:log ((T:ℝ)/ξ)<=log ((T:ℝ)/((m+1:ℕ):ℝ)):=log_le_log (div_pos h4 h6) (dl h4.le h0 he.1.le);have hH:=div_le_div₀ (sq_nonneg _) (pl h9 hd 2) h0 he.1.le;have hG:=dl (sq_nonneg (log ((T:ℝ)/((m+1:ℕ):ℝ)))) h8 (show (m:ℝ)<=((m+1:ℕ):ℝ) by push_cast;linarith);have hu:(log ((T:ℝ)/((m+1:ℕ):ℝ)))^2<=u (T - m)^2:=by dsimp[u,b3U];rw[show T+1 - (T - m)=m+1 by omega];exact pl (h9.trans hd) (by linarith) 2
       linarith[dr hu h8.le]
      have h7:∑ m∈Icc 1 (T - 2),(N ((m+2:ℕ):ℝ) - N ((m+1:ℕ):ℝ))=N (T:ℝ) - N 2:=by have h1:=qc (λ m=>N ((m+1:ℕ):ℝ)) 1 (T - 2) (by omega);dsimp only at h1;rw[show T - 2+1+1=T by omega] at h1;simpa [Nat.add_assoc] using h1
      have hy:N (T:ℝ) - N 2=(log ((T:ℝ)/2))^3/3:=by simp only[N,div_self h4.ne',log_one,zero_pow (by norm_num:3≠0),mul_zero,zero_sub];ring
      have h3:∑ m∈Icc 1 (T - 2),u (T - m)^2/(m:ℝ)<=∑ m∈Icc 1 (T - 1),u (T - m)^2/(m:ℝ):=sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega)) (λ _ _ _=>div_nonneg (sq_nonneg _) (q1 _));linarith[sum_le_sum hn,h7,hy,h3]
   have hm:=ml (show (log ((T:ℝ)/2))^3/3<=(c+log (T:ℝ))^2+∑ m∈Icc 1 (T - 1),u (T - m)^2/(m:ℝ) by linarith[sq_nonneg (c+log (T:ℝ))]) (by positivity:0<=α^2*R^2/(2*e*T));have hh:(α^2*R^2/(2*e*T))*((log ((T:ℝ)/2))^3/3)=(α^2*R^2/(6*e*T))*(log ((T:ℝ)/2))^3:=(by ring);linarith
 . rw[h5];let g:ℝ->ℝ:=λ x=>c+log ((T:ℝ)/x);let F:ℝ->ℝ:=λ x=>g 1^2+(g 1^3 - g x^3)/3
   have hC:∑ m∈Icc 1 (T - 1),u (T - m)^2/(m:ℝ)<=(c+log (T:ℝ))^2+(c+log (T:ℝ))^3/3:=by
    have hp:∀ m∈Icc 1 (T - 1),u (T - m)^2/(m:ℝ)<=g (m:ℝ)^2/(m:ℝ):=λ m hm=>by
     have hr:=(mem_Icc.mp hm).1;have hD:=(mem_Icc.mp hm).2;have h8:(0:ℝ)<m:=q0 (by omega);have h0:(0:ℝ)<((m+1:ℕ):ℝ):=(by positivity);have hq:0<=u (T - m):=by dsimp[u,b3U];rw[show T+1 - (T - m)=m+1 by omega];exact add_nonneg hc.le (log_nonneg ((one_le_div h0).mpr (q2 (by omega))))
     have hs:u (T - m)<=g (m:ℝ):=by dsimp[u,b3U];rw[show T+1 - (T - m)=m+1 by omega];exact add_le_add_left (log_le_log (div_pos h4 h0) (dl h4.le h8 (q2 (Nat.le_succ m)))) c
     exact dr (pl hq hs 2) h8.le
    have h2:∑ m∈Icc 1 (T - 1),g (m:ℝ)^2/(m:ℝ)<=F ((T - 1:ℕ):ℝ):=by
     refine zF F (λ x=>g x^2/x) (show 1<=T - 1 by omega) (λ x hx=>?_) (λ a ha b hb hab=>?_) (by simp[F])
     . have hg:=(zG T x h4 (by linarith[hx.1])).const_add c
       exact (by convert ((hg.pow 3).const_sub (g 1^3)).div_const 3 using 1;field_simp;ring:HasDerivAt (λ t=>(g 1^3 - g t^3)/3) (g x^2/x) x).const_add (g 1^2)
     . have hk:0<b:=by linarith[hb.1]
       have hv:0<=g b:=add_nonneg hc.le (log_nonneg ((one_le_div hk).mpr (hb.2.trans (q2 (Nat.sub_le T 1)))));exact div_le_div₀ (sq_nonneg _) (pl hv (add_le_add_left (log_le_log (div_pos h4 hk) (dl h4.le (by linarith[ha.1]) hab)) c) 2) (by linarith[ha.1]) hab
    have hz:F ((T - 1:ℕ):ℝ)<=(c+log (T:ℝ))^2+(c+log (T:ℝ))^3/3:=by
     have hi:0<=g ((T - 1:ℕ):ℝ):=add_nonneg hc.le (log_nonneg ((one_le_div (q0 (by omega))).mpr (q2 (Nat.sub_le T 1))));dsimp[F];rw[show g 1=c+log (T:ℝ) by simp[g]];linarith[pow_nonneg hi 3]
    exact (sum_le_sum hp).trans (h2.trans hz)
   have hm:=ml (show (c+log (T:ℝ))^2+∑ m∈Icc 1 (T - 1),u (T - m)^2/(m:ℝ)<=((c+log (T:ℝ))^3+6*(c+log (T:ℝ))^2)/3 by linarith) (by positivity:0<=α^2*R^2/(2*e*T));have hh:(α^2*R^2/(2*e*T))*(((c+log (T:ℝ))^3+6*(c+log (T:ℝ))^2)/3)=(α^2*R^2/(6*e*T))*((c+log (T:ℝ))^3+6*(c+log (T:ℝ))^2):=(by ring);linarith
def theoremB3_orabona_optimality_stmt : Prop :=
  ∀ (T : ℕ) (lam : ℕ → ℝ), 2 ≤ T →
    let W := fun t : ℕ => ∑ s ∈ range (t + 1), lam s
    (∀ v : ℕ → ℝ, lam 0 * (∑ u ∈ Icc 1 T, v u) + ∑ s ∈ Icc 1 (T - 1), lam s * (∑ u ∈ Icc s T, (v u - v s)) =
      W (T - 1) * v T + ∑ t ∈ Icc 1 (T - 1), (((T - t + 1 : ℕ) : ℝ) * W (t - 1) - ((T - t : ℕ) : ℝ) * W t) * v t) ∧
    (W (T - 1) = 1 → (∀ t ∈ Icc 1 (T - 1), ((T - t : ℕ) : ℝ) * W t ≤ ((T - t + 1 : ℕ) : ℝ) * W (t - 1)) →
      1 / (T : ℝ) ≤ lam 0 ∧ (lam 0 = 1 / (T : ℝ) ↔ lam 0 = 1 / (T : ℝ) ∧ ∀ s ∈ Icc 1 (T - 1), lam s = 1 / (((T - s : ℕ) : ℝ) * ((T - s + 1 : ℕ) : ℝ))))
theorem theoremB3_orabona_optimality : theoremB3_orabona_optimality_stmt := by
 intro T lam hT;let W:ℕ->ℝ:=λ t=>∑ s∈range (t+1),lam s;have hl:W 0=lam 0:=by simp[W]
 have hi:∀ t,1<=t->W t - W (t - 1)=lam t:=λ t ht=>by dsimp[W];rw[show t+1=(t - 1+1)+1 by omega,sum_range_succ,show t - 1+1=t by omega];ring
 constructor
 . intro v
   have h9:∑ u∈Icc 1 T,v u=(∑ u∈Icc 1 (T - 1),v u)+v T:=by conv_lhs=>rw[show T=(T - 1)+1 by omega];rw[sum_Icc_succ_top (by omega),show T - 1+1=T by omega]
   have ha:∀ s∈Icc 1 (T - 1),∑ u∈Icc s T,(v u - v s)=(v T+∑ u∈Icc s (T - 1),v u) - ((T - s+1:ℕ):ℝ)*v s:=λ s hs=>by
    have hg:=(mem_Icc.mp hs).1;have hf:=(mem_Icc.mp hs).2;have h6:∑ u∈Icc s T,v u=(∑ u∈Icc s (T - 1),v u)+v T:=by conv_lhs=>rw[show T=(T - 1)+1 by omega];rw[sum_Icc_succ_top (by omega),show T - 1+1=T by omega]
    rw[sum_sub_distrib,sum_const,Nat.card_Icc,nsmul_eq_mul,show T+1 - s=T - s+1 by omega,h6];ring
   have h8:∑ s∈Icc 1 (T - 1),lam s*(∑ u∈Icc s (T - 1),v u)=∑ t∈Icc 1 (T - 1),(∑ s∈Icc 1 t,lam s)*v t:=by
    simp_rw [mul_sum,sum_mul]
    calc _=∑ s∈Icc 1 (T - 1),∑ t∈Icc 1 (T - 1),if s<=t then lam s*v t else 0:=sum_congr rfl λ s hs=>by simp only [mem_Icc] at hs;rw[<- sum_filter];congr 1;ext t;simp only[mem_filter,mem_Icc];omega
      _=∑ t∈Icc 1 (T - 1),∑ s∈Icc 1 (T - 1),if s<=t then lam s*v t else 0:=sum_comm
      _=_:=sum_congr rfl λ t ht=>by simp only [mem_Icc] at ht;rw[<- sum_filter];congr 1;ext s;simp only[mem_filter,mem_Icc];omega
   have hb:W (T - 1)=lam 0+∑ s∈Icc 1 (T - 1),lam s:=by dsimp[W];rw[show T - 1+1=T by omega,show range T=insert 0 (Icc 1 (T - 1)) by ext x;simp only[mem_range,mem_insert,mem_Icc];omega,sum_insert (by simp)]
   have h7:∀ t∈Icc 1 (T - 1),lam 0+(∑ s∈Icc 1 t,lam s) - ((T - t+1:ℕ):ℝ)*lam t=((T - t+1:ℕ):ℝ)*W (t - 1) - ((T - t:ℕ):ℝ)*W t:=λ t ht=>by
    have hm:=(mem_Icc.mp ht).1;have ho:lam 0+∑ s∈Icc 1 t,lam s=W t:=by dsimp[W];rw[show range (t+1)=insert 0 (Icc 1 t) by ext x;simp only[mem_range,mem_insert,mem_Icc];omega,sum_insert (by simp)]
    rw[ho,<- hi t hm,show ((T - t+1:ℕ):ℝ)=((T - t:ℕ):ℝ)+1 by push_cast;ring];ring
   rw[h9,sum_congr rfl λ s hs=>congrArg (lam s*.) (ha s hs)];simp_rw [mul_sub,mul_add];rw[sum_sub_distrib,sum_add_distrib,<- sum_mul,h8,mul_sum];have hh:(∑ t∈Icc 1 (T - 1),lam 0*v t)+(∑ t∈Icc 1 (T - 1),(∑ s∈Icc 1 t,lam s)*v t) - (∑ t∈Icc 1 (T - 1),lam t*(((T - t+1:ℕ):ℝ)*v t))=∑ t∈Icc 1 (T - 1),(((T - t+1:ℕ):ℝ)*W (t - 1) - ((T - t:ℕ):ℝ)*W t)*v t:=by
    rw[<- sum_add_distrib,<- sum_sub_distrib];exact sum_congr rfl λ t ht=>by rw[<- h7 t ht];ring
   change _=W (T - 1)*v T+∑ t∈Icc 1 (T - 1),(((T - t+1:ℕ):ℝ)*W (t - 1) - ((T - t:ℕ):ℝ)*W t)*v t;rw[hb];linarith
 . intro hj h3;change W (T - 1)=1 at hj;change ∀ t∈Icc 1 (T - 1),((T - t:ℕ):ℝ)*W t<=((T - t+1:ℕ):ℝ)*W (t - 1) at h3
   have h4:∀ k ≤ T - 1,((T - (T - 1 - k):ℕ):ℝ)*W (T - 1 - k)>=1:=by
    intro k;induction k with
    | zero=>intro _;simp[show T - (T - 1)=1 by omega,hj]
    | succ k ih=>intro hk;have h6:=h3 (T - 1 - k) (by simp only[mem_Icc];omega);rw[show T - 1 - k - 1=T - 1 - (k+1) by omega,show T - (T - 1 - k)+1=T - (T - 1 - (k+1)) by omega] at h6;linarith[ih (by omega)]
   have h0:=h4 (T - 1) le_rfl;simp only [tsub_self,Nat.sub_zero,hl] at h0;have hp:(0:ℝ)<T:=(by positivity);refine ⟨by rw[div_le_iff₀ hp];linarith,⟨λ heq=>⟨heq,λ s hs=>?_⟩,λ h=>h.1⟩⟩;have h5:∀ t ≤ T - 1,((T - t:ℕ):ℝ)*W t=1:=λ t ht=>by
    have hn:1<=((T - t:ℕ):ℝ)*W t:=by have h:=h4 (T - 1 - t) (by omega);rwa [show T - 1 - (T - 1 - t)=t by omega] at h
    have hq:((T - t:ℕ):ℝ)*W t<=(T:ℝ)*W 0:=by
     clear hn;induction t with | zero=>simp | succ t ih=>have h6:=h3 (t+1) (by simp only[mem_Icc];omega);simp only [Nat.add_sub_cancel] at h6;rw[show T - (t+1)+1=T - t by omega] at h6;exact h6.trans (ih (by omega))
    have:(T:ℝ)*W 0=1:=by rw[hl,heq];field_simp
    linarith
   have hg:=(mem_Icc.mp hs).1;have hf:=(mem_Icc.mp hs).2;have h1:(0:ℝ)<((T - s:ℕ):ℝ):=q0 (by omega);have h2:(0:ℝ)<((T - s+1:ℕ):ℝ):=(by positivity);have he:W s=1/((T - s:ℕ):ℝ):=by rw[eq_div_iff h1.ne'];linarith[h5 s hf]
   have hd:W (s - 1)=1/((T - s+1:ℕ):ℝ):=by have h:=h5 (s - 1) (by omega);rw[show T - (s - 1)=T - s+1 by omega] at h;rw[eq_div_iff h2.ne'];linarith
   rw[<- hi s hg,he,hd];have hc:((T - s+1:ℕ):ℝ)=((T - s:ℕ):ℝ)+1:=(by push_cast; ring);field_simp;linarith
end H19_01

/-! ## Public Target Verification & Axiom Checks -/
example : H19_01.theoremA1_spectral_identity_stmt := H19_01.theoremA1_spectral_identity
#print axioms H19_01.theoremA1_spectral_identity
example : H19_01.theoremA1_one_step_interpolation_stmt := H19_01.theoremA1_one_step_interpolation
#print axioms H19_01.theoremA1_one_step_interpolation
example : H19_01.theoremA1_eq10_quadratic_stmt := H19_01.theoremA1_eq10_quadratic
#print axioms H19_01.theoremA1_eq10_quadratic
example : H19_01.theoremA1_young_cancellation_stmt := H19_01.theoremA1_young_cancellation
#print axioms H19_01.theoremA1_young_cancellation
example : H19_01.theoremA1_quadratic_last_iterate_stmt := H19_01.theoremA1_quadratic_last_iterate
#print axioms H19_01.theoremA1_quadratic_last_iterate
example : H19_01.corollaryA1_greedy_golden_ratio_stmt := H19_01.corollaryA1_greedy_golden_ratio
#print axioms H19_01.corollaryA1_greedy_golden_ratio
example : H19_01.theoremA2_scalar_upper_stmt := H19_01.theoremA2_scalar_upper
#print axioms H19_01.theoremA2_scalar_upper
example : H19_01.theoremA2_commuting_upper_stmt := H19_01.theoremA2_commuting_upper
#print axioms H19_01.theoremA2_commuting_upper
example : H19_01.theoremA2_1d_matching_lower_stmt := H19_01.theoremA2_1d_matching_lower
#print axioms H19_01.theoremA2_1d_matching_lower
example : H19_01.theoremA3_tree_hessians_valid_stmt := H19_01.theoremA3_tree_hessians_valid
#print axioms H19_01.theoremA3_tree_hessians_valid
example : H19_01.theoremA3_part1_distance_decrease_stmt := H19_01.theoremA3_part1_distance_decrease
#print axioms H19_01.theoremA3_part1_distance_decrease
example : H19_01.theoremA3_part2_supercommuting_risk_stmt := H19_01.theoremA3_part2_supercommuting_risk
#print axioms H19_01.theoremA3_part2_supercommuting_risk
example : H19_01.theoremA3_part2_plateau_stmt := H19_01.theoremA3_part2_plateau
#print axioms H19_01.theoremA3_part2_plateau
example : H19_01.theoremA4_halfspace_properties_stmt := H19_01.theoremA4_halfspace_properties
#print axioms H19_01.theoremA4_halfspace_properties
example : H19_01.theoremA4_1d_limit_recurrence_stmt := H19_01.theoremA4_1d_limit_recurrence
#print axioms H19_01.theoremA4_1d_limit_recurrence
example : H19_01.theoremA4_lemma3_sharpness_2d_stmt := H19_01.theoremA4_lemma3_sharpness_2d
#print axioms H19_01.theoremA4_lemma3_sharpness_2d
example : H19_01.propositionB0_universal_reduction_stmt := H19_01.propositionB0_universal_reduction
#print axioms H19_01.propositionB0_universal_reduction
example : H19_01.theoremB2_halfspace_refutation_stmt := H19_01.theoremB2_halfspace_refutation
#print axioms H19_01.theoremB2_halfspace_refutation
example : H19_01.theoremB2_2d_t2_witness_stmt := H19_01.theoremB2_2d_t2_witness
#print axioms H19_01.theoremB2_2d_t2_witness
example : H19_01.theoremB3_lemma9_sum_stmt := H19_01.theoremB3_lemma9_sum
#print axioms H19_01.theoremB3_lemma9_sum
example : H19_01.theoremB3_lemma12_pointwise_stmt := H19_01.theoremB3_lemma12_pointwise
#print axioms H19_01.theoremB3_lemma12_pointwise
example : H19_01.theoremB3_eq6_discrete_stmt := H19_01.theoremB3_eq6_discrete
#print axioms H19_01.theoremB3_eq6_discrete
example : H19_01.theoremB3_multiscale_h_half_stmt := H19_01.theoremB3_multiscale_h_half
#print axioms H19_01.theoremB3_multiscale_h_half
example : H19_01.theoremB3_log_sharpness_stmt := H19_01.theoremB3_log_sharpness
#print axioms H19_01.theoremB3_log_sharpness
example : H19_01.theoremB3_orabona_optimality_stmt := H19_01.theoremB3_orabona_optimality
#print axioms H19_01.theoremB3_orabona_optimality
