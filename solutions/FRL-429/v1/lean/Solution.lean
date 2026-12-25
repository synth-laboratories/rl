import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Probability.Moments.SubGaussian
set_option autoImplicit false
open scoped BigOperators Classical
open MeasureTheory Real Finset Filter
namespace FrontierRL.FRL429
noncomputable section
section
private abbrev m_a (K T:ℕ):=Fin T->Fin K
private abbrev m_l (K T:ℕ):=Fin T->Fin K->ℝ
private abbrev m_v (K:ℕ):=Fin K->ℝ
private abbrev m_pa:=@measurable_pi_apply
private abbrev m_I:=Set.Icc (0:ℝ) 1
def clamp01 (x:ℝ):ℝ:=max 0 (min 1 x)
lemma clamp01_mem (x:ℝ):clamp01 x∈m_I:=⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
lemma clamp01_eq_of_mem {x:ℝ}(h:x∈m_I):clamp01 x=x:=by simp[clamp01,min_eq_right h.2,max_eq_right h.1]
lemma measurable_clamp01:Measurable clamp01:=measurable_const.max (measurable_const.min measurable_id)
private abbrev m_mc:=measurable_clamp01
private lemma m_asub {a b:ℝ}(ha:a∈m_I)(hb:b∈m_I):|a-b|<=1:=abs_le.mpr ⟨by linarith[ha.1,hb.2],by linarith[ha.2,hb.1]⟩
private lemma m_mp {α β:Type*}[MeasurableSpace α][MeasurableSpace β]{μ:Measure α}{ν:Measure β}{f:α->β}{g:β->ℝ}(h:MeasurePreserving f μ ν)(hg:AEStronglyMeasurable g ν):∫ x,g (f x) ∂μ=∫ y,g y ∂ν:=by rw[<-h.map_eq];exact (integral_map h.measurable.aemeasurable (by rwa[h.map_eq])).symm
structure BanditPolicy (K:ℕ) where
 prob:(t:ℕ)->(Fin t->Fin K×ℝ)->m_v K
 prob_nonneg:∀ t h i,0<=prob t h i
 prob_sum_one:∀ t h,∑ i,prob t h i=1
 prob_measurable:∀ t,Measurable (fun h:Fin t->Fin K×ℝ=>prob t h)
private abbrev m_B:=BanditPolicy
structure DetAdversary (K:ℕ) where
 loss:(t:ℕ)->m_a K t->m_v K
 loss_mem:∀ t x i,loss t x i∈m_I
private abbrev m_D:=DetAdversary
def snocEquiv (K T:ℕ):m_a K (T+1)≃m_a K T×Fin K:=⟨fun x=>(Fin.init x,x (Fin.last T)),fun p=>Fin.snoc p.1 p.2,Fin.snoc_init_self,fun p=>by ext<;>simp⟩
variable {K:ℕ}
lemma BanditPolicy.prob_le_one (P:m_B K)(t:ℕ)(h:Fin t->Fin K×ℝ)(i:Fin K):P.prob t h i<=1:=P.prob_sum_one t h ▸ single_le_sum (fun j _=>P.prob_nonneg t h j) (mem_univ i)
def prefixActs {T:ℕ}(x:m_a K T){t:ℕ}(ht:t<=T):m_a K t:=fun s=>x ⟨s.1,s.2.trans_le ht⟩
def obsHistory (a:m_D K){t:ℕ}(x:m_a K t):Fin t->Fin K×ℝ:=fun s=>(x s,a.loss s.1 (prefixActs x s.2.le) (x s))
lemma sum_fin_succ_acts {T:ℕ}(f:m_a K (T+1)->ℝ):∑ x,f x=∑ p:m_a K T,∑ i,f (Fin.snoc p i):=by rw[<-(snocEquiv K T).symm.sum_comp,Fintype.sum_prod_type];rfl
section
variable (P:m_B K)(a:m_D K)
def pathWeight {T:ℕ}(x:m_a K T):ℝ:=∏ t:Fin T,P.prob t.1 (obsHistory a (prefixActs x t.2.le)) (x t)
lemma pathWeight_nonneg {T:ℕ}(x:m_a K T):0<=pathWeight P a x:=prod_nonneg fun t _=>P.prob_nonneg t.1 _ _
lemma pathWeight_zero (x:m_a K 0):pathWeight P a x=1:=by simp[pathWeight]
end
lemma pathWeight_succ {T:ℕ}(P:m_B K)(a:m_D K)(x:m_a K (T+1)):pathWeight P a x=pathWeight P a (Fin.init x)*P.prob T (obsHistory a (Fin.init x)) (x (Fin.last T)):=by rw[pathWeight,Fin.prod_univ_castSucc];rfl
section
variable (P:m_B K)(a:m_D K)
lemma sum_pathWeight_eq_one (T:ℕ):∑ x:m_a K T,pathWeight P a x=1:=by
 induction T with
 | zero=>simp[pathWeight]
 | succ T ih=>simp[sum_fin_succ_acts,pathWeight_succ,<-mul_sum,P.prob_sum_one,ih]
def detExpect (T:ℕ)(f:m_a K T->ℝ):ℝ:=∑ x,pathWeight P a x*f x
section
variable (T:ℕ)
lemma detExpect_const (c:ℝ):detExpect P a T (fun _=>c)=c:=by simp[detExpect,<-sum_mul,sum_pathWeight_eq_one]
lemma detExpect_add (f g:m_a K T->ℝ):detExpect P a T (fun x=>f x+g x)=detExpect P a T f+detExpect P a T g:=by simp[detExpect,mul_add,sum_add_distrib]
lemma detExpect_sub (f g:m_a K T->ℝ):detExpect P a T (fun x=>f x-g x)=detExpect P a T f-detExpect P a T g:=by simp[detExpect,mul_sub,sum_sub_distrib]
lemma detExpect_smul (c:ℝ)(f:m_a K T->ℝ):detExpect P a T (fun x=>c*f x)=c*detExpect P a T f:=by simp[detExpect,mul_sum,mul_left_comm]
lemma detExpect_mono {f g:m_a K T->ℝ}(h:∀ x,f x<=g x):detExpect P a T f<=detExpect P a T g:=sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (h x) (pathWeight_nonneg P a x)
section
variable {f:m_a K T->ℝ}
lemma detExpect_nonneg (h:∀ x,0<=f x):0<=detExpect P a T f:=detExpect_const _ _ _ 0 ▸ detExpect_mono _ _ _ h
lemma detExpect_le_const {c:ℝ}(h:∀ x,f x<=c):detExpect P a T f<=c:=(detExpect_mono _ _ _ h).trans_eq (detExpect_const _ _ _ c)
lemma detExpect_abs_le {c:ℝ}(h:∀ x,|f x|<=c):|detExpect P a T f|<=c:=abs_le.mpr ⟨(detExpect_const _ _ _ (-c)).symm.trans_le (detExpect_mono _ _ _ fun x=>(abs_le.mp (h x)).1),detExpect_le_const _ _ _ fun x=>(abs_le.mp (h x)).2⟩
end
end
end
lemma detExpect_sum {ι:Type*}(P:m_B K)(a:m_D K)(T:ℕ)(s:Finset ι)(f:ι->m_a K T->ℝ):detExpect P a T (fun x=>∑ j∈s,f j x)=∑ j∈s,detExpect P a T (f j):=by simp only[detExpect,mul_sum];exact sum_comm
lemma detExpect_succ {T:ℕ}(P:m_B K)(a:m_D K)(f:m_a K (T+1)->ℝ):detExpect P a (T+1) f=detExpect P a T fun p=>∑ i,P.prob T (obsHistory a p) i*f (Fin.snoc p i):=by simp[detExpect,sum_fin_succ_acts,mul_sum,pathWeight_succ,mul_assoc]
lemma detExpect_prefix (P:m_B K)(a:m_D K){t T:ℕ}(ht:t<=T)(f:m_a K t->ℝ):detExpect P a T (fun x=>f (prefixActs x ht))=detExpect P a t f:=by
 induction T with
 | zero=>obtain rfl:t=0:=(by omega);rfl
 | succ T ih=>
  rcases ht.eq_or_lt with rfl|h;. rfl
  have hl:t<=T:=by omega
  simpa[detExpect_succ,show ∀ (p:m_a K T) i,prefixActs (Fin.snoc p i) ht=prefixActs p hl from fun _ _=>funext fun s=>by simp[prefixActs,Fin.snoc,s.2.trans_le hl],<-sum_mul,P.prob_sum_one] using ih hl
lemma detExpect_round {T:ℕ}(P:m_B K)(a:m_D K)(t:Fin T)(f:m_a K t.1->m_v K):detExpect P a T (fun x=>f (prefixActs x t.2.le) (x t))=detExpect P a t.1 fun p=>∑ i,P.prob t.1 (obsHistory a p) i*f p i:=by
 have h:=detExpect_prefix P a t.2 (fun q=>f (Fin.init q) (q (Fin.last t.1)))
 rw[detExpect_succ] at h;simpa using h
section
variable (P:m_B K)(a:m_D K)(T:ℕ)(j:Fin K)
def detArmRegret:ℝ:=detExpect P a T fun x=>∑ t:Fin T,(a.loss t.1 (prefixActs x t.2.le) (x t)-a.loss t.1 (prefixActs x t.2.le) j)
lemma detArmRegret_eq_prob_sum:detArmRegret P a T j=∑ t:Fin T,detExpect P a t.1 fun p=>∑ i,P.prob t.1 (obsHistory a p) i*(a.loss t.1 p i-a.loss t.1 p j):=by rw[detArmRegret,detExpect_sum];exact sum_congr rfl fun t _=>detExpect_round _ _ _ (fun p i=>a.loss _ p i-a.loss _ p j)
lemma detArmRegret_abs_le:|detArmRegret P a T j|<=T:=detExpect_abs_le _ _ _ fun _=>(abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ _=>m_asub (a.loss_mem _ _ _) (a.loss_mem _ _ _)).trans_eq (by simp))
end
structure RandAdversary (K:ℕ)(Ω:Type*) [MeasurableSpace Ω] where
 μ:Measure Ω
 isProb:IsProbabilityMeasure μ
 adv:Ω->m_D K
 loss_measurable:∀ t x i,Measurable (fun w=>(adv w).loss t x i)
attribute [instance] RandAdversary.isProb
private abbrev m_R:=RandAdversary
section
variable {Ω:Type*} [MeasurableSpace Ω]
lemma measurable_obsHistory (R:m_R K Ω){t:ℕ}(x:m_a K t):Measurable fun w=>obsHistory (R.adv w) x:=measurable_pi_lambda _ fun s=>measurable_const.prodMk (R.loss_measurable s.1 (prefixActs x s.2.le) (x s))
section
variable (P:m_B K)(R:m_R K Ω)
lemma measurable_pathWeight {T:ℕ}(x:m_a K T):Measurable fun w=>pathWeight P (R.adv w) x:=measurable_prod _ fun t _=>(m_pa (x t)).comp ((P.prob_measurable t.1).comp (measurable_obsHistory R (prefixActs x t.2.le)))
lemma measurable_detExpect (T:ℕ)(f:Ω->m_a K T->ℝ)(hf:∀ x,Measurable fun w=>f w x):Measurable fun w=>detExpect P (R.adv w) T (f w):=measurable_sum _ fun x _=>(measurable_pathWeight P R x).mul (hf x)
lemma measurable_detArmRegret (T:ℕ)(j:Fin K):Measurable fun w=>detArmRegret P (R.adv w) T j:=measurable_detExpect P R T _ fun _=>measurable_sum _ fun t _=>(R.loss_measurable t.1 _ _).sub (R.loss_measurable t.1 _ _)
lemma integrable_detArmRegret (T:ℕ)(j:Fin K):Integrable (fun w=>detArmRegret P (R.adv w) T j) R.μ:=Integrable.of_bound (measurable_detArmRegret P R T j).aestronglyMeasurable T (ae_of_all _ fun _=>by rw[norm_eq_abs];exact detArmRegret_abs_le _ _ _ _)
def randArmRegret (T:ℕ)(j:Fin K):ℝ:=∫ w,detArmRegret P (R.adv w) T j ∂R.μ
end
end
section
variable (hK:2<=K){Ω:Type*} [MeasurableSpace Ω](P:m_B K)(R:m_R K Ω)(T:ℕ)
def advPseudoRegret:ℝ:=univ.sup' ⟨⟨0,by omega⟩,mem_univ _⟩ (randArmRegret P R T)
lemma advPseudoRegret_le_of_det (B:ℝ)(hd:∀ (a:m_D K)(j:Fin K),detArmRegret P a T j<=B):advPseudoRegret hK P R T<=B:=by rw[advPseudoRegret,sup'_le_iff];exact fun j _=>(integral_mono (integrable_detArmRegret P R T j) (integrable_const B) fun w=>hd (R.adv w) j).trans_eq (by simp)
end
structure StochEnv (K:ℕ) where
 ν:Measure (m_v K)
 isProb:IsProbabilityMeasure ν
 support_Icc:∀ᵐ x ∂ν,∀ i,x i∈m_I
attribute [instance] StochEnv.isProb
private abbrev m_S:=StochEnv
namespace StochEnv
section
variable (E:m_S K)
def mean (i:Fin K):ℝ:=∫ x,x i ∂E.ν
def gap (j i:Fin K):ℝ:=E.mean i-E.mean j
lemma integrable_eval (i:Fin K):Integrable (fun x:m_v K=>x i) E.ν:=Integrable.of_bound (m_pa i).aestronglyMeasurable 1 (E.support_Icc.mono fun _ h=>by rw[norm_eq_abs,abs_of_nonneg (h i).1];exact (h i).2)
lemma mean_mem_Icc (i:Fin K):E.mean i∈m_I:=let s:=E.support_Icc;⟨integral_nonneg_of_ae (s.mono fun _ h=>(h i).1),(integral_mono_ae (E.integrable_eval i) (integrable_const 1) (s.mono fun _ h=>(h i).2)).trans_eq (by simp)⟩
lemma gap_self (j:Fin K):E.gap j j=0:=sub_self _
lemma gap_le_one (j i:Fin K):E.gap j i<=1:=by unfold gap;linarith[(E.mean_mem_Icc i).2,(E.mean_mem_Icc j).1]
end
end StochEnv
def HasUniqueBestArm (E:m_S K)(j:Fin K):Prop:=∀ i,i≠j->0<E.gap j i
lemma StochEnv.gap_nonneg_of_uniqueBest {E:m_S K}{j:Fin K}(hb:HasUniqueBestArm E j)(i:Fin K):0<=E.gap j i:=if h:i=j then by subst h;simp[StochEnv.gap] else (hb i h).le
def obliviousAdv (w:ℕ->m_v K):m_D K:=⟨fun t _ i=>clamp01 (w t i),fun _ _ _=>clamp01_mem _⟩
def finObliviousAdv {T:ℕ}(l:m_l K T):m_D K:=⟨fun t _ i=>if h:t<T then clamp01 (l ⟨t,h⟩ i) else 0,fun t _ _=>by dsimp;split_ifs;exacts[clamp01_mem _,⟨le_rfl,zero_le_one⟩]⟩
private abbrev m_f:=@finObliviousAdv
section
variable {T:ℕ}
lemma finObliviousAdv_eq_obliviousAdv_lt (w:ℕ->m_v K){t:ℕ}(ht:t<T)(x:m_a K t)(i:Fin K):(finObliviousAdv fun s:Fin T=>w s.1).loss t x i=(obliviousAdv w).loss t x i:=by simp[finObliviousAdv,obliviousAdv,ht]
lemma obsHistory_finObliviousAdv (w:ℕ->m_v K){t:ℕ}(ht:t<=T)(x:m_a K t):obsHistory (finObliviousAdv fun s:Fin T=>w s.1) x=obsHistory (obliviousAdv w) x:=by ext s<;>simp[obsHistory,finObliviousAdv,obliviousAdv,s.2.trans_le ht]
lemma pathWeight_finObliviousAdv (P:m_B K)(w:ℕ->m_v K)(x:m_a K T):pathWeight P (finObliviousAdv fun s:Fin T=>w s.1) x=pathWeight P (obliviousAdv w) x:=prod_congr rfl fun t _=>by rw[obsHistory_finObliviousAdv w t.2.le]
lemma detArmRegret_finObliviousAdv (P:m_B K)(w:ℕ->m_v K)(j:Fin K):detArmRegret P (finObliviousAdv fun s:Fin T=>w s.1) T j=detArmRegret P (obliviousAdv w) T j:=by simp_rw[detArmRegret,detExpect,pathWeight_finObliviousAdv];simp[finObliviousAdv,obliviousAdv]
end
def finRangeEquiv (T:ℕ):Fin T≃(range T:Set ℕ):=⟨fun t=>⟨t.1,mem_coe.mpr (mem_range.mpr t.2)⟩,fun s=>⟨s.1,mem_range.mp (mem_coe.mp s.2)⟩,fun _=>rfl,fun _=>rfl⟩
private lemma m_mf {T:ℕ}(t:ℕ)(x:m_a K t)(i:Fin K):Measurable fun l:m_l K T=>(m_f l).loss t x i:=by
 dsimp[m_f,finObliviousAdv];split_ifs with h;. exact m_mc.comp ((m_pa i).comp (m_pa (⟨t,h⟩:Fin T)))
 . exact measurable_const
section
variable (E:m_S K)
def stochAsRandAdv:m_R K (ℕ->m_v K):=⟨Measure.infinitePi fun _:ℕ=>E.ν,inferInstance,obliviousAdv,fun t _ i=>m_mc.comp ((m_pa i).comp (m_pa t))⟩
def lossMeasure (T:ℕ):Measure (m_l K T):=Measure.pi fun _:Fin T=>E.ν
instance lossMeasure_isProb (T:ℕ):IsProbabilityMeasure (lossMeasure E T):=by unfold lossMeasure;infer_instance
lemma measurePreserving_prefixLoss (T:ℕ):MeasurePreserving (fun (w:ℕ->m_v K)(t:Fin T)=>w t.1) (Measure.infinitePi fun _:ℕ=>E.ν) (lossMeasure E T):=by convert (measurePreserving_piCongrLeft (fun _:Fin T=>E.ν) (finRangeEquiv T).symm).comp ⟨measurable_restrict _,Measure.infinitePi_map_restrict (fun _:ℕ=>E.ν)⟩ using 1
def finStochRandAdv (T:ℕ):m_R K (m_l K T):=⟨lossMeasure E T,inferInstance,finObliviousAdv,m_mf⟩
end
private abbrev m_m:=@lossMeasure
lemma randArmRegret_stoch_eq_fin (P:m_B K)(E:m_S K)(T:ℕ)(j:Fin K):randArmRegret P (stochAsRandAdv E) T j=∫ l,detArmRegret P (finObliviousAdv l) T j ∂lossMeasure E T:=
 (integral_congr_ae (ae_of_all _ fun w=>(detArmRegret_finObliviousAdv P w j).symm)).trans (m_mp (measurePreserving_prefixLoss E T) (measurable_detArmRegret P (finStochRandAdv E T) T j).aestronglyMeasurable)
section
variable {T:ℕ}
lemma measurable_finObsHistory {t:ℕ}(x:m_a K t):Measurable fun l:m_l K T=>obsHistory (finObliviousAdv l) x:=measurable_pi_lambda _ fun s=>measurable_const.prodMk (m_mf s.1 _ (x s))
private lemma m_mpb {t:ℕ}(P:m_B K)(p:m_a K t)(i:Fin K):Measurable fun l:m_l K T=>P.prob t (obsHistory (m_f l) p) i:=(m_pa i).comp ((P.prob_measurable t).comp (measurable_finObsHistory p))
lemma measurable_finPathWeight (P:m_B K)(x:m_a K T):Measurable fun l:m_l K T=>pathWeight P (finObliviousAdv l) x:=measurable_prod _ fun _ _=>m_mpb P _ _
lemma integral_lossMeasure_succ (E:m_S K)(f:m_l K (T+1)->ℝ)(hf:Integrable f (lossMeasure E (T+1))):∫ l,f l ∂lossMeasure E (T+1)=∫ l0,(∫ x,f (Fin.snoc l0 x) ∂E.ν) ∂lossMeasure E T:=by
 let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (T+1)=>m_v K) (Fin.last T);have h:=measurePreserving_piFinSuccAbove (fun _:Fin (T+1)=>E.ν) (Fin.last T)
 unfold lossMeasure at hf ⊢;rw[<-h.symm.integral_comp' (g:=f)]
 exact (integral_prod_symm (f∘e.symm) ((h.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf)).trans (by simp_rw[Function.comp_apply,show ∀ p,e.symm p=Fin.snoc p.2 p.1 from fun p=>funext (Fin.lastCases (by simp[e]) fun _=>by simp[e])])
def prefixLoss (l:m_l K T){t:ℕ}(ht:t<=T):m_l K t:=fun s=>l ⟨s.1,s.2.trans_le ht⟩
lemma obsHistory_finObliviousAdv_prefix {t:ℕ}(l:m_l K T)(ht:t<=T)(x:m_a K t):obsHistory (finObliviousAdv l) x=obsHistory (finObliviousAdv (prefixLoss l ht)) x:=by ext s<;>simp[obsHistory,finObliviousAdv,prefixLoss,s.2,s.2.trans_le ht]
lemma pathWeight_finObliviousAdv_prefix {t:ℕ}(P:m_B K)(l:m_l K T)(ht:t<=T)(x:m_a K t):pathWeight P (finObliviousAdv l) x=pathWeight P (finObliviousAdv (prefixLoss l ht)) x:=prod_congr rfl fun s _=>by rw[obsHistory_finObliviousAdv_prefix l (s.2.le.trans ht),obsHistory_finObliviousAdv_prefix (prefixLoss l ht) s.2.le];rfl
end
private abbrev m_q:=@prefixLoss
private abbrev m_hp:=@obsHistory_finObliviousAdv_prefix
section
variable (E:m_S K){t T:ℕ}(ht:t<=T)
lemma measurePreserving_prefixLoss_fin:MeasurePreserving (fun l:m_l K T=>prefixLoss l ht) (lossMeasure E T) (lossMeasure E t):=by
 induction T with
 | zero=>obtain rfl:t=0:=(by omega);exact MeasurePreserving.id _
 | succ T ih=>
  rcases ht.eq_or_lt with rfl|hlt;. exact MeasurePreserving.id _
  convert (ih (by omega)).comp (measurePreserving_snd.comp (measurePreserving_piFinSuccAbove (fun _:Fin (T+1)=>E.ν) (Fin.last T))) using 1
  ext l s i;simp[prefixLoss,MeasurableEquiv.piFinSuccAbove,Fin.init]
lemma integral_lossMeasure_prefix (f:m_l K t->ℝ)(hf:AEStronglyMeasurable f (lossMeasure E t)):∫ l,f (prefixLoss l ht) ∂lossMeasure E T=∫ l,f l ∂lossMeasure E t:=m_mp (measurePreserving_prefixLoss_fin E ht) hf
end
private def m_rd {N:ℕ}(P:m_B K)(t:ℕ)(l:m_l K N)(v:m_v K):ℝ:=detExpect P (m_f l) t fun p=>∑ i,P.prob t (obsHistory (m_f l) p) i*v i
private lemma m_rd_pre {N M t:ℕ}(P:m_B K)(ht:t<=M)(hm:M<=N)(l:m_l K N)(v:m_v K):m_rd P t l v=m_rd P t (m_q l hm) v:=
 sum_congr rfl fun p _=>by rw[pathWeight_finObliviousAdv_prefix P l (ht.trans hm),pathWeight_finObliviousAdv_prefix P (m_q l hm) ht];congr 1;exact sum_congr rfl fun _ _=>by rw[m_hp l (ht.trans hm),m_hp (m_q l hm) ht];rfl
private lemma m_int_rd {N:ℕ}(P:m_B K)(E:m_S K)(t:ℕ)(f:m_l K N->m_v K)(hm:∀ i,Measurable fun l=>f l i)(hb:∀ l i,|f l i|<=1):Integrable (fun l=>m_rd P t l (f l)) (m_m E N):=
 Integrable.of_bound (measurable_sum _ fun p _=>(measurable_prod _ fun s _=>m_mpb P (prefixActs p s.2.le) (p s)).mul (measurable_sum _ fun i _=>(m_mpb P p i).mul (hm i))).aestronglyMeasurable 1
  (ae_of_all _ fun l=>by rw[norm_eq_abs];exact detExpect_abs_le _ _ _ fun _=>(abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _=>by rw[abs_mul,abs_of_nonneg (P.prob_nonneg _ _ _)];exact mul_le_of_le_one_right (P.prob_nonneg _ _ _) (hb l i)).trans_eq (P.prob_sum_one _ _)))
lemma randArmRegret_stoch_eq_mean_sum (P:m_B K)(E:m_S K)(T:ℕ)(j:Fin K):randArmRegret P (stochAsRandAdv E) T j=∑ t:Fin T,∫ l,detExpect P (finObliviousAdv l) t.1 (fun p=>∑ i:Fin K,P.prob t.1 (obsHistory (finObliviousAdv l) p) i*(E.mean i-E.mean j)) ∂lossMeasure E t.1:=by
 rw[randArmRegret_stoch_eq_fin];let cl (x:m_v K) i:=clamp01 (x i)-clamp01 (x j);let ie:=E.integrable_eval
 have h1 l:detArmRegret P (m_f l) T j=∑ t:Fin T,m_rd P t.1 l (cl (l t)):=by simp[detArmRegret_eq_prob_sum,m_rd,cl,m_f,finObliviousAdv]
 have hcm {N:ℕ}(s:Fin N) i:Measurable fun l:m_l K N=>cl (l s) i:=(m_mc.comp ((m_pa i).comp (m_pa s))).sub (m_mc.comp ((m_pa j).comp (m_pa s)))
 have hae i:(fun x=>cl x i)=ᵐ[E.ν] fun x=>x i-x j:=E.support_Icc.mono fun _ h=>by simp[cl,clamp01_eq_of_mem (h _)]
 have hi i:=((ie i).sub (ie j)).congr (hae i).symm;have hm i:=(integral_congr_ae (hae i)).trans (integral_sub (ie i) (ie j))
 have hb (x y:ℝ):=m_asub (clamp01_mem x) (clamp01_mem y)
 simp_rw[h1];rw[integral_finset_sum _ fun t _=>m_int_rd P E t.1 _ (hcm t) fun _ _=>hb _ _]
 refine sum_congr rfl fun t _=>?_
 let g (l:m_l K _):=m_rd P t.1 l (cl (l (Fin.last t.1)))
 have hg:=m_int_rd P E t.1 _ (hcm (Fin.last t.1)) fun _ _=>hb _ _
 rw[show (fun l=>m_rd P t.1 l (cl (l t)))=fun l=>g (m_q l t.2) from funext fun l=>m_rd_pre P t.1.le_succ t.2 l _,integral_lossMeasure_prefix E t.2 g hg.1,integral_lossMeasure_succ E g hg]
 refine integral_congr_ae (ae_of_all _ fun l0=>?_)
 simp_rw[show ∀ x,g (Fin.snoc l0 x)=m_rd P t.1 l0 (cl x) from fun x=>by dsimp only[g];rw[m_rd_pre P le_rfl t.1.le_succ,show m_q (Fin.snoc l0 x) t.1.le_succ=l0 from by ext s i;simp[m_q,prefixLoss,Fin.snoc,s.2],Fin.snoc_last]]
 have hI (c:m_v K):=integrable_finset_sum univ fun i _=>(hi i).const_mul (c i)
 simp only[m_rd,detExpect,integral_finset_sum _ fun _ _=>(hI _).const_mul _,integral_const_mul,integral_finset_sum _ fun i _=>(hi i).const_mul _,hm];rfl
section
variable (hK:2<=K)(P:m_B K)(E:m_S K)(T:ℕ)
def stochPseudoRegret:ℝ:=advPseudoRegret hK P (stochAsRandAdv E) T
lemma stochPseudoRegret_eq_bestArm {j:Fin K}(hb:HasUniqueBestArm E j):stochPseudoRegret hK P E T=randArmRegret P (stochAsRandAdv E) T j:=by
 refine le_antisymm ?_ (le_sup' (randArmRegret P (stochAsRandAdv E) T) (mem_univ j))
 rw[stochPseudoRegret,advPseudoRegret,sup'_le_iff];intro k _;simp_rw[randArmRegret_stoch_eq_mean_sum];refine sum_le_sum fun t _=>?_
 have hi m:=m_int_rd (N:=t.1) P E t.1 (fun _ i=>E.mean i-E.mean m) (fun _=>measurable_const) fun _ i=>m_asub (E.mean_mem_Icc i) (E.mean_mem_Icc m)
 exact integral_mono (hi k) (hi j) fun l=>detExpect_mono _ _ _ fun _=>sum_le_sum fun _ _=>mul_le_mul_of_nonneg_left (by linarith[show 0<=E.mean k-E.mean j from E.gap_nonneg_of_uniqueBest hb k]) (P.prob_nonneg _ _ _)
lemma stochPseudoRegret_nonneg {j:Fin K}(hb:HasUniqueBestArm E j):0<=stochPseudoRegret hK P E T:=by
 rw[stochPseudoRegret_eq_bestArm hK P E T hb,randArmRegret_stoch_eq_mean_sum]
 exact sum_nonneg fun _ _=>integral_nonneg fun _=>detExpect_nonneg _ _ _ fun _=>sum_nonneg fun i _=>mul_nonneg (P.prob_nonneg _ _ _) (E.gap_nonneg_of_uniqueBest hb i)
end
def ValidGap (K:ℕ)(Δ:m_v K):Prop:=∃ j,Δ j=0/\∀ i,i≠j->0<Δ i/\Δ i<=1/2
lemma ValidGap.unique_best {Δ:m_v K}{a b:Fin K}(h1:Δ a=0/\∀ i,i≠a->0<Δ i/\Δ i<=1/2)(h2:Δ b=0/\∀ i,i≠b->0<Δ i/\Δ i<=1/2):a=b:=by by_contra h;linarith[(h1.2 b (Ne.symm h)).1,h2.1]
def bernMeasure (p:ℝ):Measure ℝ:=ENNReal.ofReal (1-p)•Measure.dirac 0+ENNReal.ofReal p•Measure.dirac 1
lemma bernMeasure_isProb {p:ℝ}(hp:p∈m_I):IsProbabilityMeasure (bernMeasure p):=⟨by simp[bernMeasure,<-ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1]⟩
lemma bernMeasure_support_Icc {p:ℝ}:∀ᵐ x ∂bernMeasure p,x∈m_I:=by rw[ae_iff];change bernMeasure p m_Iᶜ=0;simp[bernMeasure,m_I,Measure.dirac_apply' _ measurableSet_Icc.compl]
lemma bernMeasure_mean {p:ℝ}(hp:p∈m_I):∫ x,x ∂bernMeasure p=p:=by rw[bernMeasure,integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)];simp[ENNReal.toReal_ofReal hp.1]
section
variable (Δ:m_v K)(hΔ:ValidGap K Δ)
include hΔ
private abbrev m_bm:=fun i=>bernMeasure (1/2+Δ i)
private lemma m_bmem (i:Fin K):1/2+Δ i∈m_I:=by rcases hΔ with ⟨j,h0,hp⟩;exact if h:i=j then by subst h;norm_num[h0] else by have:=hp i h;constructor<;>linarith
private lemma m_bip (i:Fin K):IsProbabilityMeasure (m_bm Δ i):=bernMeasure_isProb (m_bmem Δ hΔ i)
def bernoulliEnv:m_S K:=⟨Measure.pi (m_bm Δ),by haveI:=m_bip Δ hΔ;infer_instance,by haveI:=m_bip Δ hΔ;exact ae_all_iff.mpr fun i=>(measurePreserving_eval (m_bm Δ) i).quasiMeasurePreserving.ae bernMeasure_support_Icc⟩
lemma bernoulliEnv_mean (i:Fin K):(bernoulliEnv Δ hΔ).mean i=1/2+Δ i:=by haveI:=m_bip Δ hΔ;exact (m_mp (measurePreserving_eval (m_bm Δ) i) measurable_id.aestronglyMeasurable).trans (bernMeasure_mean (m_bmem Δ hΔ i))
lemma bernoulliEnv_gap {j:Fin K}(h0:Δ j=0)(i:Fin K):(bernoulliEnv Δ hΔ).gap j i=Δ i:=by simp[StochEnv.gap,bernoulliEnv_mean,h0]
lemma bernoulliEnv_uniqueBestArm {j:Fin K}(h0:Δ j=0)(hp:∀ i,i≠j->0<Δ i/\Δ i<=1/2):HasUniqueBestArm (bernoulliEnv Δ hΔ) j:=fun i hi=>by rw[bernoulliEnv_gap _ _ h0];exact (hp i hi).1
end
end
section
private lemma p_eb {x:ℝ} (hx:|x|<=1):let s:=1+x+x^2/2+x^3/6+x^4/24+x^5/120;let e:=|x|^6*(7/4320);s-e<=exp x/\exp x<=s+e:=by
 have h:=exp_bound hx (n:=6) (by norm_num);simp[sum_range_succ,Nat.factorial] at h;rw[abs_le] at h;norm_num at h;constructor<;>linarith
lemma exp_one_bounds:(2.69:ℝ)<exp 1/\exp 1<2.72:=by have h:=p_eb (x:=1) (by norm_num);norm_num at h;constructor<;>linarith
lemma log_two_gt:(0.693:ℝ)<log 2:=by have h:=(p_eb (x:=0.693) (by norm_num)).2;norm_num at h;exact (lt_log_iff_exp_lt two_pos).2 (by linarith)
lemma log_two_lt:log 2<0.694:=by have h:=(p_eb (x:=0.694) (by norm_num)).1;norm_num at h;exact (log_lt_iff_lt_exp two_pos).2 (by linarith)
lemma log_ten_lt:log 10<2.304:=by
 have h:=pow_le_pow_left₀ (by norm_num) (p_eb (x:=96/125) (by norm_num)).1 3
 rw[<-exp_nat_mul] at h;norm_num at h;exact (log_lt_iff_lt_exp (by norm_num)).2 (by linarith)
lemma log_101_gt_four:(4:ℝ)<log 101:=(lt_log_iff_exp_lt (by norm_num)).2 (by rw[show (4:ℝ)=(4:ℕ)*1 by norm_num,exp_nat_mul];exact (pow_lt_pow_left₀ exp_one_bounds.2 (exp_pos 1).le (by norm_num)).trans (by norm_num))
lemma log_log_101_gt_one:(1:ℝ)<log (log 101):=(lt_log_iff_exp_lt (by linarith[log_101_gt_four])).2 (by linarith[exp_one_bounds.2,log_101_gt_four])
private lemma p_l4 {x:ℝ} (hx:1<=x):4<log (x+100):=log_101_gt_four.trans_le (log_le_log (by norm_num) (by linarith))
lemma log_log_add100_gt_one {x:ℝ} (hx:1<=x):(1:ℝ)<log (log (x+100)):=have:=log_101_gt_four;log_log_101_gt_one.trans_le (by gcongr;linarith)
def Tepoch (k:ℕ):ℕ:=if k=0 then 0 else 2^(2^k)
lemma Tepoch_pos {k} (hk:1<=k):Tepoch k=2^(2^k):=by simp[Tepoch,Nat.ne_of_gt hk]
lemma Tepoch_sq {k} (hk:1<=k):Tepoch (k+1)=Tepoch k*Tepoch k:=by rw[Tepoch_pos (by omega),Tepoch_pos hk,<-pow_add,pow_succ,mul_two]
lemma Tepoch_strictMono:StrictMono Tepoch:=strictMono_nat_of_lt_succ fun
 | 0=>by simp[Tepoch]
 | k+1=>by rw[Tepoch_pos (by omega),Tepoch_pos (by omega)];exact Nat.pow_lt_pow_right (by omega) (Nat.pow_lt_pow_right (by omega) (by omega))
lemma Tepoch_mono:Monotone Tepoch:=Tepoch_strictMono.monotone
lemma lt_Tepoch_self r:r<Tepoch (r+1):=by rw[Tepoch_pos (by omega)];exact (Nat.lt_succ_self r).trans (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self)
lemma exists_epoch_ge r:∃ k,1<=k/\r<=Tepoch k:=⟨r+1,by omega,(lt_Tepoch_self r).le⟩
def epochOf (r:ℕ):ℕ:=Nat.find (exists_epoch_ge r)
lemma epochOf_spec r:1<=epochOf r/\r<=Tepoch (epochOf r):=Nat.find_spec (exists_epoch_ge r)
lemma epochOf_pos r:1<=epochOf r:=(epochOf_spec r).1
lemma le_Tepoch_epochOf r:r<=Tepoch (epochOf r):=(epochOf_spec r).2
lemma Tepoch_pred_lt_of_pos {r} (hr:1<=r):Tepoch (epochOf r-1)<r:=by
 have:=epochOf_pos r;by_cases h:epochOf r=1;simp[h,Tepoch];omega
 by_contra h1;exact Nat.find_min (exists_epoch_ge r) (show epochOf r-1<epochOf r by omega) ⟨by omega,by omega⟩
lemma epochOf_eq_iff {r k} (hr:1<=r) (hk:1<=k):epochOf r=k↔Tepoch (k-1)<r/\r<=Tepoch k:=
 ⟨fun h=>h▸⟨Tepoch_pred_lt_of_pos hr,le_Tepoch_epochOf r⟩,fun ⟨hl,hh⟩=>le_antisymm (Nat.find_min' _ ⟨hk,hh⟩)
  (by by_contra h;have:=Tepoch_mono (show epochOf r<=k-1 by omega);have:=le_Tepoch_epochOf r;omega)⟩
lemma epochOf_mono:Monotone epochOf:=fun _ _ h=>Nat.find_min' _ ⟨epochOf_pos _,h.trans (le_Tepoch_epochOf _)⟩
lemma epochOf_one:epochOf 1=1:=(epochOf_eq_iff le_rfl le_rfl).2 (by simp[Tepoch])
lemma epochOf_succ_cases {r} (hr:1<=r):(epochOf (r+1)=epochOf r/\r<Tepoch (epochOf r))\/(epochOf (r+1)=epochOf r+1/\r=Tepoch (epochOf r)):=by
 rcases lt_or_eq_of_le (le_Tepoch_epochOf r) with h|h
 . exact .inl ⟨(epochOf_eq_iff (by omega) (epochOf_pos r)).2 ⟨(Tepoch_pred_lt_of_pos hr).trans (by omega),h⟩,h⟩
 . exact .inr ⟨(epochOf_eq_iff (by omega) (by omega)).2 ⟨by simp;omega,by have:=Tepoch_strictMono (lt_add_one (epochOf r));omega⟩,h⟩
private lemma p_Tnn m:(0:ℝ)<=Tepoch m:=Nat.cast_nonneg _
private lemma p_logT m:0<log ((Tepoch m:ℝ)+2):=log_pos (by linarith[p_Tnn m])
private lemma p_kp {K:ℕ} (hK:2<=K):(0:ℝ)<K:=Nat.cast_pos.2 (by omega)
def hCap (K k:ℕ):ℝ:=if k<=1 then 0 else sqrt (Tepoch (k-1))/(4*sqrt K*log ((Tepoch k:ℝ)+2))
lemma hCap_nonneg K k:0<=hCap K k:=by rw[hCap];split_ifs;rfl;have:=p_logT k;positivity
lemma hCap_pos {K k} (hK:2<=K) (hk:2<=k):0<hCap K k:=by rw[hCap,if_neg (by omega),Tepoch_pos (by omega)];have:=p_kp hK;have:=p_logT k;positivity
lemma hCap_step_ratio {K k} (hK:2<=K) (hk:2<=k):hCap K k*(2:ℝ)^(2^(k-2)-1)<hCap K (k+1):=by
 rw[hCap,hCap,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel];set e:=2^(k-2)
 have hlt:log ((Tepoch (k+1):ℝ)+2)<2*log ((Tepoch k:ℝ)+2):=by
  have:(Tepoch (k+1):ℝ)=Tepoch k*Tepoch k:=by norm_cast;exact Tepoch_sq (by omega)
  have h:=log_lt_log (by positivity) (show (Tepoch (k+1):ℝ)+2<((Tepoch k:ℝ)+2)^2 by nlinarith[p_Tnn k]);rwa[log_pow,Nat.cast_ofNat] at h
 have hsq:sqrt (Tepoch (k-1))=2*(2:ℝ)^(e-1):=by
  rw[Tepoch_pos (by omega),show 2^(k-1)=e*2 by dsimp[e];rw[<-pow_succ,show k-2+1=k-1 by omega],Nat.cast_pow,Nat.cast_ofNat,pow_mul,sqrt_sq (by positivity),<-pow_succ',Nat.sub_add_cancel (Nat.one_le_two_pow:1<=e)]
 have hs:sqrt (Tepoch k)=(2*(2:ℝ)^(e-1))^2:=by
  have:(Tepoch k:ℝ)=Tepoch (k-1)*Tepoch (k-1):=by norm_cast;simpa[Nat.sub_add_cancel (by omega:1<=k)] using Tepoch_sq (k:=k-1) (by omega)
  rw[this,sqrt_mul_self (by positivity),<-sq_sqrt (p_Tnn (k-1)),hsq]
 have:=p_logT k;have:=p_logT (k+1);have:=p_kp hK;rw[hsq,hs];field_simp;nlinarith[show 0<((2:ℝ)^(e-1))^2*sqrt K by positivity]
lemma hCap_double_step {K k} (hK:2<=K) (hk:3<=k):2*hCap K k<hCap K (k+1):=by
 have h1:1<=2^(k-2)-1:=by have:=Nat.pow_le_pow_right (by omega:0<2) (show 1<=k-2 by omega);omega
 nlinarith[hCap_step_ratio (k:=k) hK (by omega),hCap_pos (k:=k) hK (by omega),pow_le_pow_right₀ (one_le_two (α:=ℝ)) h1]
section
variable {K:ℕ} (hK:2<=K)
include hK
lemma hCap_strictMono {k} (hk:2<=k):hCap K k<hCap K (k+1):=by nlinarith[hCap_step_ratio hK hk,one_le_pow₀ (one_le_two (α:=ℝ)) (n:=2^(k-2)-1),hCap_pos hK hk]
lemma hCap_mono {a b} (ha:2<=a) (hab:a<=b):hCap K a<=hCap K b:=by
 induction b with | zero=>omega | succ b ih=>rcases eq_or_lt_of_le hab with rfl|h;exact le_rfl;exact (ih (Nat.lt_succ_iff.1 h)).trans (hCap_strictMono hK (by omega)).le
lemma hCap_ge_pow:∀ n,(2:ℝ)^n*hCap K 3<=hCap K (3+n)
 | 0=>by simp
 | n+1=>by have:=hCap_ge_pow n;have:=hCap_double_step hK (k:=3+n) (by omega);rw[show 3+(n+1)=(3+n)+1 by omega,pow_succ'];nlinarith
lemma exists_hCap_ge M:∃ k,2<=k/\M<=hCap K k:=by
 have h3:=hCap_pos hK (k:=3) (by omega);obtain ⟨n,hn⟩:=exists_nat_gt (M/hCap K 3)
 have:(n:ℝ)<=(2:ℝ)^n:=by norm_cast;exact Nat.lt_two_pow_self.le
 exact ⟨3+n,by omega,by nlinarith[(div_lt_iff₀ h3).1 hn,hCap_ge_pow hK n]⟩
lemma hCap_five_lt_four:hCap K 5<4:=by
 rw[hCap,if_neg (by omega),show (5:ℕ)-1=4 by rfl]
 have hs4:sqrt (Tepoch 4)=256:=by rw[Tepoch_pos (by omega),show (2^2^4:ℕ)=256^2 by norm_num,Nat.cast_pow,Nat.cast_ofNat,sqrt_sq (by norm_num)]
 have:(1.41:ℝ)<sqrt K:=(lt_sqrt (by norm_num)).2 (by have:(2:ℝ)<=K:=Nat.cast_le.2 hK;linarith)
 have h:=log_lt_log (by positivity) (show (2:ℝ)^32<(Tepoch 5:ℝ)+2 by rw[Tepoch_pos (by omega)];norm_num)
 rw[log_pow] at h;norm_num at h;rw[hs4,div_lt_iff₀ (by have:=p_logT 5;positivity)];nlinarith[log_two_gt]
end
def mStar (K:ℕ) (hK:2<=K):ℕ:=Nat.find (exists_hCap_ge hK 4)
section
variable {K:ℕ} (hK:2<=K)
include hK
lemma mStar_spec:2<=mStar K hK/\4<=hCap K (mStar K hK):=Nat.find_spec (exists_hCap_ge hK 4)
lemma four_le_hCap_mStar:4<=hCap K (mStar K hK):=(mStar_spec hK).2
lemma mStar_ge_six:6<=mStar K hK:=by by_contra h;linarith[four_le_hCap_mStar hK,hCap_five_lt_four hK,hCap_mono hK (mStar_spec hK).1 (by omega:mStar K hK<=5)]
lemma Tepoch_mStar_pred_gt:256*(K:ℝ)<Tepoch (mStar K hK-1):=by
 have hm:=mStar_ge_six hK;have h4:=four_le_hCap_mStar hK;unfold hCap at h4;rw[if_neg (by omega)] at h4
 have hl:(1:ℝ)<log ((Tepoch (mStar K hK):ℝ)+2):=(lt_log_iff_exp_lt (by positivity)).2 (by
  have:(1:ℝ)<=Tepoch (mStar K hK):=by norm_cast;rw[Tepoch_pos (by omega)];exact Nat.one_le_two_pow
  linarith[exp_one_bounds.2])
 have hK':=p_kp hK;have:0<sqrt K:=sqrt_pos.2 hK';rw[le_div_iff₀ (by positivity)] at h4
 have:16*sqrt K<sqrt (Tepoch (mStar K hK-1)):=by nlinarith
 nlinarith[sq_sqrt hK'.le,sq_sqrt (p_Tnn (mStar K hK-1))]
end
def cCap (K:ℕ) (hK:2<=K) (k:ℕ):ℝ:=if k<mStar K hK then 0 else min (k:ℝ) (hCap K k)
section
variable {K:ℕ} (hK:2<=K)
include hK
lemma cCap_nonneg k:0<=cCap K hK k:=by rw[cCap];split_ifs;rfl;exact le_min (by positivity) (hCap_nonneg K k)
lemma cCap_le_nat k:cCap K hK k<=k:=by rw[cCap];split_ifs;positivity;exact min_le_left _ _
lemma cCap_le_hCap k:cCap K hK k<=hCap K k:=by rw[cCap];split_ifs;exact hCap_nonneg K k;exact min_le_right _ _
lemma four_le_cCap {k} (hk:mStar K hK<=k):4<=cCap K hK k:=by rw[cCap,if_neg (by omega)];have:=mStar_ge_six hK;exact le_min (by norm_cast;omega) ((four_le_hCap_mStar hK).trans (hCap_mono hK (by omega) hk))
lemma cCap_mono:Monotone (cCap K hK):=fun a b h=>by rw[cCap,cCap];split_ifs with ha hb;rfl;exact le_min (by positivity) (hCap_nonneg K b);omega;have:=mStar_ge_six hK;exact min_le_min (Nat.cast_le.2 h) (hCap_mono hK (by omega) h)
lemma eventually_cCap_eq_nat:∃ k0,mStar K hK<=k0/\∀ k ≥ k0,cCap K hK k=k:=by
 have h3:=hCap_pos hK (k:=3) (by omega);obtain ⟨M,hM⟩:=exists_nat_gt (4/hCap K 3)
 refine ⟨max (mStar K hK) (3+2*max M 4),le_max_left _ _,fun k hk=>?_⟩
 have:=(le_max_left _ _).trans hk;have:=(le_max_right _ _).trans hk;rw[cCap,if_neg (by omega),min_eq_left];let q:=(k-3)/2
 have:(4:ℝ)<=q:=by norm_cast;omega
 have:(k:ℝ)<=2*q+4:=by norm_cast;omega
 have:(4:ℝ)<q*hCap K 3:=(div_lt_iff₀ h3).1 (hM.trans_le (Nat.cast_le.2 (by omega)))
 have hp:(q:ℝ)<=(2:ℝ)^q:=by norm_cast;exact Nat.lt_two_pow_self.le
 have:(2:ℝ)^q*(2:ℝ)^q<=(2:ℝ)^(k-3):=by rw[<-pow_add];exact pow_le_pow_right₀ one_le_two (by omega)
 have hge:=hCap_ge_pow hK (k-3);rw[show 3+(k-3)=k by omega] at hge;nlinarith[mul_le_mul hp hp (by positivity) (by positivity)]
end
def bSeqFun (x:ℝ):ℝ:=sqrt x/log (log (x+100))
def bSeq (r:ℕ):ℝ:=bSeqFun (r:ℝ)
lemma bSeqFun_hasDerivAt {x} (hx:1<=x):
  HasDerivAt bSeqFun ((1/(2*sqrt x*log (log (x+100))))*(1-2*x/((x+100)*log (x+100)*log (log (x+100))))) x:=by
 have hl1:0<log (x+100):=by linarith[p_l4 hx]
 have hl2:0<log (log (x+100)):=by linarith[log_log_add100_gt_one hx]
 have:0<sqrt x:=sqrt_pos.2 (by linarith)
 have hdn:=(hasDerivAt_rpow_const (x:=x) (p:=(1/2:ℝ)) (Or.inl (by linarith))).congr_of_eventuallyEq (Eventually.of_forall sqrt_eq_rpow)
 have hdd:=(hasDerivAt_log hl1.ne').comp x ((hasDerivAt_log (by linarith:x+100≠0)).comp x ((hasDerivAt_id x).add_const 100))
 convert hdn.div hdd hl2.ne' using 1;dsimp;rw[show (1/2:ℝ)-1=-(1/2) by norm_num,rpow_neg (by linarith),<-sqrt_eq_rpow];field_simp;nlinarith[mul_self_sqrt (show 0<=x by linarith)]
lemma bSeqFun_deriv_bounds {x} (hx:1<=x):
  0<(1/(2*sqrt x*log (log (x+100))))*(1-2*x/((x+100)*log (x+100)*log (log (x+100))))/\
  (1/(2*sqrt x*log (log (x+100))))*(1-2*x/((x+100)*log (x+100)*log (log (x+100))))<1/(2*sqrt x*log (log (x+100))):=by
 have hl1:=p_l4 hx;have hl2:=log_log_add100_gt_one hx;have:0<sqrt x:=sqrt_pos.2 (by linarith)
 set d:=(x+100)*log (x+100)*log (log (x+100));have hd:0<d:=by positivity
 have:2*x/d<1:=(div_lt_one hd).2 (by dsimp[d];have:=(by nlinarith:4*(x+100)<(x+100)*log (x+100));linarith[mul_lt_mul_of_pos_left hl2 (show 0<(x+100)*log (x+100) by positivity)])
 exact ⟨mul_pos (by positivity) (by linarith),mul_lt_of_lt_one_right (by positivity) (by linarith[div_pos (by linarith:0<2*x) hd])⟩
lemma bSeq_pos {r} (hr:1<=r):0<bSeq r:=by have h:(1:ℝ)<=r:=Nat.one_le_cast.2 hr;exact div_pos (sqrt_pos.2 (by linarith)) (by linarith[log_log_add100_gt_one h])
lemma bSeq_sub_bounds {r} (hr:1<=r):0<bSeq (r+1)-bSeq r/\bSeq (r+1)-bSeq r<1/(2*sqrt r*log (log ((r:ℝ)+100))):=by
 have hr1:(1:ℝ)<=r:=by norm_cast
 obtain ⟨ξ,hξ,hsl⟩:=exists_hasDerivAt_eq_slope bSeqFun _ (by linarith:(r:ℝ)<r+1) (fun _ h=>(bSeqFun_hasDerivAt (hr1.trans h.1)).continuousAt.continuousWithinAt) (fun _ h=>bSeqFun_hasDerivAt (hr1.trans h.1.le))
 rw[add_sub_cancel_left,div_one] at hsl;rw[bSeq,bSeq,Nat.cast_add,Nat.cast_one,<-hsl]
 have hdb:=bSeqFun_deriv_bounds (hr1.trans hξ.1.le);have:=log_log_add100_gt_one hr1;have:=p_l4 hr1;have:=hξ.1;exact ⟨hdb.1,hdb.2.trans (by gcongr)⟩
lemma bSeq_mono {r1 r2} (h1:1<=r1) (h12:r1<=r2):bSeq r1<=bSeq r2:=by induction r2 with | zero=>omega | succ r2 ih=>rcases eq_or_lt_of_le h12 with rfl|h;rfl;linarith[ih (Nat.lt_succ_iff.1 h),(bSeq_sub_bounds (r:=r2) (by omega)).1]
lemma bSeq_one_lt_one:bSeq 1<1:=by rw[bSeq,bSeqFun];norm_num;exact inv_lt_one_of_one_lt₀ log_log_101_gt_one
lemma bSeq_one_lt_six:bSeq 1<6:=by linarith[bSeq_one_lt_one]
def epsSeq (r:ℕ):ℝ:=min (1/4) (1/((r:ℝ)*sqrt (log ((r:ℝ)+10))))
lemma epsSeq_le_quarter r:epsSeq r<=1/4:=min_le_left _ _
lemma epsSeq_pos {r} (hr:1<=r):0<epsSeq r:=by have:(0:ℝ)<r:=Nat.cast_pos.2 (by omega);have:=log_pos (by linarith:(1:ℝ)<r+10);exact lt_min (by norm_num) (by positivity)
lemma epsSeq_nonneg {r} (hr:1<=r):0<=epsSeq r:=(epsSeq_pos hr).le
lemma epsSeq_anti {r1 r2} (h1:1<=r1) (h12:r1<=r2):epsSeq r2<=epsSeq r1:=by unfold epsSeq;have:(0:ℝ)<r1:=Nat.cast_pos.2 (by omega);have:=log_pos (by linarith:(1:ℝ)<r1+10);gcongr
def zPot {K:ℕ} (p:Fin K->ℝ):ℝ:=(∑ i,sqrt (p i))-1
section
variable {K:ℕ} {p:Fin K->ℝ} (hp0:∀ i,0<=p i) (hp1:∑ i,p i=1)
include hp0 hp1
lemma zPot_nonneg:0<=zPot p:=by rw[zPot];linarith[sum_le_sum (s:=univ) fun i _=>(by nlinarith[mul_self_sqrt (hp0 i),sqrt_nonneg (p i),sqrt_le_one.2 ((single_le_sum (fun j _=>hp0 j) (mem_univ i)).trans_eq hp1)]:p i<=sqrt (p i))]
lemma sum_sqrt_le_sqrt_K:∑ i,sqrt (p i)<=sqrt K:=by have h:=sum_mul_sq_le_sq_mul_sq univ (fun i=>sqrt (p i)) (fun _=>(1:ℝ));simp[sq_sqrt (hp0 _),hp1] at h;have:=sqrt_le_sqrt h;rwa[sqrt_sq (sum_nonneg fun i _=>sqrt_nonneg _)] at this
lemma zPot_le_sqrt_K:zPot p<=sqrt K:=by rw[zPot];linarith[sum_sqrt_le_sqrt_K hp0 hp1]
end
private lemma p_ne {K} (hK:2<=K):(univ:Finset (Fin K)).Nonempty:=⟨⟨0,by omega⟩,mem_univ _⟩
def ftrlCoord (A β g:ℝ):ℝ:=((β+sqrt (β^2+4*g*A))/(2*A))^2
def ftrlSum {K:ℕ} (L:Fin K->ℝ) (β:ℝ) (γ:Fin K->ℝ) (lam:ℝ):ℝ:=∑ i,ftrlCoord (L i-lam) β (γ i)
lemma ftrlCoord_pos {A β g} (hA:0<A) (hβ:0<β):0<ftrlCoord A β g:=by rw[ftrlCoord];positivity
section
variable {A β g:ℝ} (hA:0<A) (hβ:0<β) (hg:0<=g)
include hA hβ hg
lemma ftrlCoord_kkt:β/sqrt (ftrlCoord A β g)+g/ftrlCoord A β g=A:=by
 set s:=(β+sqrt (β^2+4*g*A))/(2*A);have hs:0<s:=by positivity
 change β/sqrt (s^2)+g/s^2=A;rw[sqrt_sq hs.le]
 have:(2*A*s-β)^2=β^2+4*g*A:=by rw[show 2*A*s-β=sqrt (β^2+4*g*A) by dsimp[s];field_simp;ring,sq_sqrt (by nlinarith)]
 field_simp;nlinarith
lemma ftrlCoord_le_upper:ftrlCoord A β g<=(β/A+sqrt (g/A))^2:=by
 rw[ftrlCoord];refine pow_le_pow_left₀ (by positivity) ?_ 2
 have h1:sqrt (β^2+4*g*A)<=β+2*sqrt (g*A):=sqrt_le_iff.2 ⟨by positivity,by nlinarith[sq_sqrt (mul_nonneg hg hA.le),sqrt_nonneg (g*A)]⟩
 have h2:sqrt (g*A)/A=sqrt (g/A):=by rw[sqrt_mul hg,sqrt_div hg];field_simp;rw[sq_sqrt hA.le]
 rw[<-h2];field_simp;linarith
lemma ftrlCoord_ge_lower:(β/A)^2<=ftrlCoord A β g:=by have hc:=ftrlCoord_pos (g:=g) hA hβ;exact (le_sqrt (by positivity) hc.le).1 (by rw[div_le_iff₀ hA,mul_comm,<-div_le_iff₀ (sqrt_pos.2 hc)];linarith[ftrlCoord_kkt hA hβ hg,div_nonneg hg hc.le])
end
lemma ftrlCoord_strictAnti {β g} (hβ:0<β) (hg:0<=g) {A1 A2} (hA1:0<A1) (h12:A1<A2):ftrlCoord A2 β g<ftrlCoord A1 β g:=by
 by_contra h;push_neg at h;have c1:=ftrlCoord_pos (g:=g) hA1 hβ
 linarith[ftrlCoord_kkt hA1 hβ hg,ftrlCoord_kkt (hA1.trans h12) hβ hg,div_le_div_of_nonneg_left hβ.le (sqrt_pos.2 c1) (sqrt_le_sqrt h),div_le_div_of_nonneg_left hg c1 h]
lemma ftrlSum_continuousOn {K} (hK:2<=K) (L:Fin K->ℝ) (β:ℝ) (γ:Fin K->ℝ):ContinuousOn (ftrlSum L β γ) (Set.Iio (univ.inf' (p_ne hK) L)):=by
 unfold ftrlSum ftrlCoord;exact continuousOn_finset_sum _ fun i _=>by fun_prop (disch:=intro l hl;linarith[inf'_le L (mem_univ i),Set.mem_Iio.1 hl])
section
variable {K:ℕ} (hK:2<=K) (L:Fin K->ℝ) {β:ℝ} (hβ:0<β) {γ:Fin K->ℝ} (hγ:∀ i,0<=γ i)
include hK hβ hγ
lemma ftrlSum_strictMono:StrictMonoOn (ftrlSum L β γ) (Set.Iio (univ.inf' (p_ne hK) L)):=fun _ _ _ h2 h12=>
 sum_lt_sum_of_nonempty (p_ne hK) fun i _=>ftrlCoord_strictAnti hβ (hγ i) (by linarith[inf'_le L (mem_univ i),Set.mem_Iio.1 h2]) (by linarith)
lemma exists_unique_ftrlLam:∃! lam,lam<univ.inf' (p_ne hK) L/\ftrlSum L β γ lam=1:=by
 let m:=univ.inf' (p_ne hK) L
 have hhi:1<ftrlSum L β γ (m-β/2):=by
  obtain ⟨i,_,hi⟩:=exists_mem_eq_inf' (p_ne hK) L
  have h1:=ftrlCoord_ge_lower (A:=β/2) (by linarith) hβ (hγ i)
  rw[show (β/(β/2))^2=4 by field_simp;norm_num,show β/2=L i-(m-β/2) by linarith] at h1
  have:=single_le_sum (f:=fun j=>ftrlCoord (L j-(m-β/2)) β (γ j)) (fun j _=>(ftrlCoord_pos (by linarith[inf'_le L (mem_univ j)]) hβ).le) (mem_univ i);unfold ftrlSum;linarith
 let G:=∑ i,γ i;set A:=β/2+2*K*(β^2+G)+1 with hA;have hG:0<=G:=sum_nonneg fun j _=>hγ j;have hK':=p_kp hK
 have hlo:ftrlSum L β γ (m-A)<1:=by
  refine (sum_lt_sum_of_nonempty (p_ne hK) (g:=fun _=>1/(K:ℝ)) fun i _=>?_).trans_eq (by simp[hK'.ne'])
  let d:=L i-(m-A);have hd:A<=d:=by dsimp[d];linarith[inf'_le L (mem_univ i)]
  have hg:γ i<=G:=single_le_sum (fun j _=>hγ j) (mem_univ i);have h1:1<=d:=by nlinarith
  have h3:2*K*(β^2+γ i)<d:=by nlinarith
  have h2:2*(β/d)^2+2*(γ i/d)<1/K:=by field_simp;nlinarith[mul_le_mul_of_nonneg_left h1 (show 0<=2*K*β^2 by positivity),mul_lt_mul_of_pos_right h3 (show 0<d by linarith)]
  linarith[ftrlCoord_le_upper (A:=d) (by linarith) hβ (hγ i),sq_nonneg (β/d-sqrt (γ i/d)),sq_sqrt (div_nonneg (hγ i) (by linarith:0<=d))]
 obtain ⟨l,hl,he⟩:=intermediate_value_Ioo (by nlinarith) ((ftrlSum_continuousOn hK L β γ).mono fun _ h=>h.2.trans_lt (by linarith)) ⟨hlo,hhi⟩
 exact ⟨l,⟨hl.2.trans (by linarith),he⟩,fun _ ⟨h1,h2⟩=>(ftrlSum_strictMono hK L hβ hγ).injOn h1 (hl.2.trans (by linarith)) (h2.trans he.symm)⟩
end
section
variable {K:ℕ} (hK:2<=K) (L:Fin K->ℝ) (β:ℝ) (γ:Fin K->ℝ)
def ftrlLam:ℝ:=if h:0<β/\∀ i,0<=γ i then Classical.choose (exists_unique_ftrlLam hK L h.1 h.2) else 0
def ftrlDist:Fin K->ℝ:=fun i=>ftrlCoord (L i-ftrlLam hK L β γ) β (γ i)
end
section
variable {K:ℕ} (hK:2<=K) (L:Fin K->ℝ) {β:ℝ} (hβ:0<β) {γ:Fin K->ℝ} (hγ:∀ i,0<=γ i)
include hK hβ hγ
lemma ftrlLam_spec:ftrlLam hK L β γ<univ.inf' (p_ne hK) L/\ftrlSum L β γ (ftrlLam hK L β γ)=1:=by rw[ftrlLam,dif_pos ⟨hβ,hγ⟩];exact (Classical.choose_spec (exists_unique_ftrlLam hK L hβ hγ)).1
lemma ftrlLam_lt_coord i:ftrlLam hK L β γ<L i:=(ftrlLam_spec hK L hβ hγ).1.trans_le (inf'_le L (mem_univ i))
lemma ftrlLam_lt_iff c:ftrlLam hK L β γ<c↔univ.inf' (p_ne hK) L<=c\/1<ftrlSum L β γ c:=by
 have hs:=ftrlLam_spec hK L hβ hγ;have hm:=ftrlSum_strictMono hK L hβ hγ
 rcases lt_or_ge c (univ.inf' (p_ne hK) L) with hc|hc
 . exact ⟨fun h=>.inr (hs.2▸hm hs.1 hc h),fun h=>by by_contra h1;rcases eq_or_lt_of_le (not_lt.1 h1) with rfl|hlt;linarith[hs.2,h.resolve_left hc.not_ge];linarith[hm hc hs.1 hlt,hs.2,h.resolve_left hc.not_ge]⟩
 . exact ⟨fun _=>.inl hc,fun _=>hs.1.trans_le hc⟩
lemma ftrlDist_pos i:0<ftrlDist hK L β γ i:=ftrlCoord_pos (sub_pos.2 (ftrlLam_lt_coord hK L hβ hγ i)) hβ
lemma ftrlDist_nonneg i:0<=ftrlDist hK L β γ i:=(ftrlDist_pos hK L hβ hγ i).le
lemma ftrlDist_sum_one:∑ i,ftrlDist hK L β γ i=1:=(ftrlLam_spec hK L hβ hγ).2
lemma ftrlDist_kkt i:β/sqrt (ftrlDist hK L β γ i)+γ i/ftrlDist hK L β γ i=L i-ftrlLam hK L β γ:=ftrlCoord_kkt (sub_pos.2 (ftrlLam_lt_coord hK L hβ hγ i)) hβ (hγ i)
end
section
variable {K:ℕ} (hK:2<=K) {α:Type*} [MeasurableSpace α] {L:α->Fin K->ℝ} {β:α->ℝ} {γ:α->Fin K->ℝ}
  (hLm:∀ i,Measurable fun x=>L x i) (hβm:Measurable β) (hγm:∀ i,Measurable fun x=>γ x i) (hβ:∀ x,0<β x) (hγ:∀ x i,0<=γ x i)
include hK hLm hβm hγm hβ hγ
lemma measurable_ftrlLam_comp:Measurable fun x=>ftrlLam hK (L x) (β x) (γ x):=measurable_of_Iio fun c=>by
 rw[show (fun x=>ftrlLam hK (L x) (β x) (γ x))⁻¹' Set.Iio c=(⋃ i,(fun x=>L x i)⁻¹' Set.Iic c)∪{x|1<ftrlSum (L x) (β x) (γ x) c} by ext x;simp[ftrlLam_lt_iff hK (L x) (hβ x) (hγ x),inf'_le_iff]]
 exact .union (.iUnion fun i=>hLm i measurableSet_Iic) ((show Measurable fun x=>ftrlSum (L x) (β x) (γ x) c by unfold ftrlSum ftrlCoord;fun_prop) measurableSet_Ioi)
lemma measurable_ftrlDist_comp i:Measurable fun x=>ftrlDist hK (L x) (β x) (γ x) i:=by unfold ftrlDist ftrlCoord;have:=measurable_ftrlLam_comp hK hLm hβm hγm hβ hγ;fun_prop
end
def mixDist {K:ℕ} (p:Fin K->ℝ) (ε:ℝ):Fin K->ℝ:=fun i=>(1-ε)*p i+ε/(K:ℝ)
lemma mixDist_pos {K} (hK:2<=K) {p:Fin K->ℝ} (hp:∀ i,0<=p i) {ε} (hε0:0<ε) (hε1:ε<=1) i:0<mixDist p ε i:=add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hp i)) (div_pos hε0 (p_kp hK))
lemma mixDist_sum_one {K} (hK:2<=K) {p:Fin K->ℝ} (hp1:∑ i,p i=1) (ε:ℝ):∑ i,mixDist p ε i=1:=by unfold mixDist;rw[sum_add_distrib,<-mul_sum,hp1];simp;have:=(p_kp hK).ne';field_simp;ring
def empMean {K:ℕ} (N:Fin K->ℕ) (S:Fin K->ℝ) (i:Fin K):ℝ:=if 1<=N i then S i/(N i:ℝ) else 1/2
def confRadius (K k:ℕ) (N:Fin K->ℕ) (i:Fin K):ℝ:=sqrt (log (4*(K:ℝ)*(2:ℝ)^k*((max (N i) 1:ℕ):ℝ)^2)/(2*((max (N i) 1:ℕ):ℝ)))
structure PolicyState (K:ℕ) where
 Lhat:Fin K->ℝ
 U:ℝ
 N:Fin K->ℕ
 S:Fin K->ℝ
 gamma:Fin K->ℝ
def initState (K:ℕ):PolicyState K:=⟨fun _=>0,36,fun _=>0,fun _=>0,fun _=>0⟩
def activeBeta {K} (t:ℕ) (st:PolicyState K):ℝ:=max (sqrt st.U) (bSeq (t+1))
lemma activeBeta_ge_six {K t} {st:PolicyState K} (hU:36<=st.U):6<=activeBeta t st:=((le_sqrt (by norm_num) (by linarith)).2 (by linarith)).trans (le_max_left _ _)
private lemma p_βp {K t} {st:PolicyState K} (hU:36<=st.U):0<activeBeta t st:=lt_of_lt_of_le (by norm_num) (activeBeta_ge_six hU)
private lemma p_c {α β} [MeasurableSpace α] [MeasurableSpace β] {c:β}:Measurable fun _:α=>c:=measurable_const
section
variable {K:ℕ} (hK:2<=K)
section
variable (k:ℕ) (N:Fin K->ℕ) (S:Fin K->ℝ)
def deltaBar (i:Fin K):ℝ:=univ.sup' (p_ne hK) fun j=>max 0 ((empMean N S i+confRadius K k N i)-(empMean N S j-confRadius K k N j))
def gammaTilde (i:Fin K):ℝ:=if deltaBar hK k N S i=0 then cCap K hK k else min (cCap K hK k) (max 4 (1/(4*deltaBar hK k N S i)))
def epochUpdateGamma (gammaPrev:Fin K->ℝ):Fin K->ℝ:=if k<mStar K hK then fun _=>0 else fun i=>max (gammaPrev i) (gammaTilde hK k N S i)
end
lemma gammaTilde_bounds {k} (hk:mStar K hK<=k) N S i:4<=gammaTilde hK k N S i/\gammaTilde hK k N S i<=cCap K hK k:=by have hc:=four_le_cCap hK hk;rw[gammaTilde];split_ifs;exact ⟨hc,le_rfl⟩;exact ⟨le_min hc (le_max_left _ _),min_le_left _ _⟩
def stepBaseline (t:ℕ):ℝ:=if epochOf (t+1)<mStar K hK then 0 else 1/2
section
variable (t:ℕ) (st:PolicyState K)
def activeGamma:Fin K->ℝ:=if t=Tepoch (epochOf (t+1)-1) then epochUpdateGamma hK (epochOf (t+1)) st.N st.S st.gamma else st.gamma
def activeP:Fin K->ℝ:=ftrlDist hK st.Lhat (activeBeta t st) (activeGamma hK t st)
def activePtilde:Fin K->ℝ:=mixDist (activeP hK t st) (epsSeq (t+1))
def stepState (obs:Fin K×ℝ):PolicyState K:=
 {Lhat:=fun i=>st.Lhat i+(stepBaseline hK t+if i=obs.1 then (obs.2-stepBaseline hK t)/activePtilde hK t st i else 0),
  U:=st.U+zPot (activeP hK t st)/sqrt K,N:=fun i=>if i=obs.1 then st.N i+1 else st.N i,
  S:=fun i=>if i=obs.1 then st.S i+obs.2 else st.S i,gamma:=activeGamma hK t st}
end
def runState:(t:ℕ)->(Fin t->Fin K×ℝ)->PolicyState K
 | 0,_=>initState K
 | t+1,hist=>stepState hK t (runState t fun s=>hist s.castSucc) (hist (Fin.last t))
structure ValidState (t:ℕ) (st:PolicyState K):Prop where
 U_ge:36<=st.U
 gamma_zero_early:t<Tepoch (mStar K hK-1)->∀ i,st.gamma i=0
 gamma_bounds_late:Tepoch (mStar K hK-1)<t->∀ i,4<=st.gamma i/\st.gamma i<=cCap K hK (epochOf t)
 gamma_nonneg:∀ i,0<=st.gamma i
 gamma_le_cap:∀ i,st.gamma i<=cCap K hK (epochOf t)
lemma initState_valid:ValidState hK 0 (initState K):=⟨le_rfl,fun _ _=>rfl,fun h=>by omega,fun _=>le_rfl,fun _=>cCap_nonneg hK _⟩
section
variable {t:ℕ} {st:PolicyState K} (hv:ValidState hK t st)
include hv
lemma activeGamma_valid:
  (∀ i,st.gamma i<=activeGamma hK t st i)/\
  (epochOf (t+1)<mStar K hK->∀ i,activeGamma hK t st i=0)/\
  (mStar K hK<=epochOf (t+1)->∀ i,4<=activeGamma hK t st i/\activeGamma hK t st i<=cCap K hK (epochOf (t+1)))/\
  (∀ i,0<=activeGamma hK t st i)/\(∀ i,activeGamma hK t st i<=cCap K hK (epochOf (t+1))):=by
 have hm:=mStar_ge_six hK;have hk:=epochOf_pos (t+1);rw[activeGamma];split_ifs with hst
 . rw[epochUpdateGamma];split_ifs with hlt
   . have hz:=hv.gamma_zero_early (hst▸Tepoch_strictMono (by omega))
     exact ⟨fun i=>(hz i).le,fun _ _=>rfl,fun _=>by omega,fun _=>le_rfl,fun _=>cCap_nonneg hK _⟩
   . have hg i:=gammaTilde_bounds hK (not_lt.1 hlt) st.N st.S i
     have hm' i:=max_le ((hv.gamma_le_cap i).trans (cCap_mono hK (epochOf_mono (Nat.le_succ t)))) (hg i).2
     exact ⟨fun _=>le_max_left _ _,fun _=>by omega,fun _ i=>⟨(hg i).1.trans (le_max_right _ _),hm' i⟩,fun i=>(hv.gamma_nonneg i).trans (le_max_left _ _),hm'⟩
 . have ht:1<=t:=by by_contra h;rw[show t=0 by omega] at hst;simp[epochOf_one,Tepoch] at hst
   rcases epochOf_succ_cases ht with ⟨he,hlt'⟩|⟨hs,heq⟩
   . exact ⟨fun _=>le_rfl,fun h i=>hv.gamma_zero_early (hlt'.trans_le (Tepoch_mono (by omega))) i,
      fun h i=>by rw[he] at h ⊢;exact hv.gamma_bounds_late ((Tepoch_mono (by omega)).trans_lt (Tepoch_pred_lt_of_pos ht)) i,
      hv.gamma_nonneg,fun i=>he▸hv.gamma_le_cap i⟩
   . exact (hst (by rw[hs,Nat.add_sub_cancel];exact heq)).elim
private lemma p_ap0 i:0<=activeP hK t st i:=ftrlDist_nonneg hK _ (p_βp hv.U_ge) (activeGamma_valid hK hv).2.2.2.1 i
private lemma p_ap1:∑ i,activeP hK t st i=1:=ftrlDist_sum_one hK _ (p_βp hv.U_ge) (activeGamma_valid hK hv).2.2.2.1
lemma stepState_valid obs:ValidState hK (t+1) (stepState hK t st obs):=by
 have hag:=activeGamma_valid hK hv;have:=mStar_ge_six hK
 exact ⟨by dsimp[stepState];linarith[hv.U_ge,div_nonneg (zPot_nonneg (p_ap0 hK hv) (p_ap1 hK hv)) (sqrt_nonneg (K:ℝ))],
  fun ht i=>hag.2.1 (by have h:epochOf (t+1)<=mStar K hK-1:=Nat.find_min' _ ⟨by omega,by omega⟩;omega) i,
  fun ht i=>hag.2.2.1 (by by_contra h;have:=le_Tepoch_epochOf (t+1);have:=Tepoch_mono (show epochOf (t+1)<=mStar K hK-1 by omega);omega) i,
  hag.2.2.2.1,hag.2.2.2.2⟩
end
lemma runState_valid:∀ t hist,ValidState hK t (runState hK t hist)
 | 0,_=>initState_valid hK
 | _+1,_=>stepState_valid hK (runState_valid _ _) _
lemma runState_N_eq:∀ t hist i,(runState hK t hist).N i=(univ.filter fun s=>(hist s).1=i).card
 | 0,_,_=>by simp[runState,initState]
 | t+1,h,i=>by dsimp[runState,stepState];rw[runState_N_eq t,card_filter,card_filter,Fin.sum_univ_castSucc];by_cases hc:(h (Fin.last t)).1=i<;>simp[hc,Ne.symm]
lemma runState_S_eq:∀ t hist i,(runState hK t hist).S i=∑ s,if (hist s).1=i then (hist s).2 else 0
 | 0,_,_=>by simp[runState,initState]
 | t+1,h,i=>by dsimp[runState,stepState];rw[runState_S_eq t,Fin.sum_univ_castSucc];by_cases hc:(h (Fin.last t)).1=i<;>simp[hc,Ne.symm]
private def p_MS {α} [MeasurableSpace α] (st:α->PolicyState K):=
 (∀ i,Measurable fun x=>(st x).Lhat i)/\Measurable (fun x=>(st x).U)/\(∀ i,Measurable fun x=>(st x).N i)/\
 (∀ i,Measurable fun x=>(st x).S i)/\(∀ i,Measurable fun x=>(st x).gamma i)
section
variable {α:Type*} [MeasurableSpace α] (t:ℕ) {st:α->PolicyState K} (hm:p_MS st)
include hm
private lemma p_mG i:Measurable fun x=>activeGamma hK t (st x) i:=by
 rcases hm with ⟨_,_,hN,hS,hγ⟩;unfold activeGamma;split_ifs
 . unfold epochUpdateGamma;split_ifs;exact p_c
   refine (hγ i).max ?_
   let k:=epochOf (t+1);let u j x:=empMean (st x).N (st x).S j;let r j x:=confRadius K k (st x).N j
   have hμ j:Measurable (u j):=.ite ((hN j) .of_discrete) ((hS j).div (measurable_from_top.comp (hN j))) p_c
   have hr j:Measurable (r j):=by have:Measurable fun x=>((max ((st x).N j) 1:ℕ):ℝ):=measurable_from_top.comp ((hN j).max p_c);dsimp[r,confRadius];fun_prop
   let f j x:=max 0 (u i x+r i x-(u j x-r j x));have hf j:Measurable (f j):=by dsimp[f];fun_prop
   have hd:Measurable fun x=>deltaBar hK k (st x).N (st x).S i:=measurable_of_Iic fun c=>by rw[show (fun x=>deltaBar hK k (st x).N (st x).S i)⁻¹' Set.Iic c=⋂ j,(f j)⁻¹' Set.Iic c by ext x;simp[deltaBar,f,u,r,sup'_le_iff]];exact .iInter fun j=>hf j measurableSet_Iic
   exact .ite (hd (measurableSet_singleton 0)) p_c (by fun_prop)
 . exact hγ i
private lemma p_mP (hv:∀ x,ValidState hK t (st x)) i:Measurable fun x=>activeP hK t (st x) i:=
 measurable_ftrlDist_comp hK hm.1 (by have:=hm.2.1;unfold activeBeta;fun_prop) (p_mG hK t hm) (fun x=>p_βp (hv x).U_ge) (fun x=>(activeGamma_valid hK (hv x)).2.2.2.1) i
end
lemma measurable_runState_fields:∀ t,
  (∀ i,Measurable fun h=>(runState hK t h).Lhat i)/\Measurable (fun h=>(runState hK t h).U)/\
  (∀ i,Measurable fun h=>(runState hK t h).N i)/\(∀ i,Measurable fun h=>(runState hK t h).S i)/\
  (∀ i,Measurable fun h=>(runState hK t h).gamma i)
 | 0=>⟨fun _=>p_c,p_c,fun _=>p_c,fun _=>p_c,fun _=>p_c⟩
 | t+1=>by
  rcases measurable_runState_fields t with ⟨hL,hU,hN,hS,hγ⟩;let H:=Fin (t+1)->Fin K×ℝ
  have hpr:Measurable fun (h:H) (s:Fin t)=>h s.castSucc:=by fun_prop
  have h0:p_MS fun h:H=>runState hK t fun s=>h s.castSucc:=⟨fun i=>(hL i).comp hpr,hU.comp hpr,fun i=>(hN i).comp hpr,fun i=>(hS i).comp hpr,fun i=>(hγ i).comp hpr⟩
  have hp:=p_mP hK t h0 fun _=>runState_valid hK t _
  have s i:MeasurableSet {h:H|i=(h (Fin.last t)).1}:=by simp only[eq_comm (a:=i)];exact (measurable_pi_apply _).fst (measurableSet_singleton i)
  exact ⟨fun i=>(h0.1 i).add (p_c.add (.ite (s i) (by have:=hp i;unfold activePtilde mixDist;fun_prop) p_c)),
   h0.2.1.add (((measurable_sum _ fun j _=>by have:=hp j;fun_prop).sub p_c).div p_c),
   fun i=>.ite (s i) ((h0.2.2.1 i).add p_c) (h0.2.2.1 i),fun i=>.ite (s i) ((h0.2.2.2.1 i).add (by fun_prop)) (h0.2.2.2.1 i),p_mG hK t h0⟩
lemma runState_U_mono t hist:(runState hK t fun s=>hist s.castSucc).U<=(runState hK (t+1) hist).U:=by dsimp[runState,stepState];have hv:=runState_valid hK t fun s=>hist s.castSucc;linarith[div_nonneg (zPot_nonneg (p_ap0 hK hv) (p_ap1 hK hv)) (sqrt_nonneg (K:ℝ))]
lemma activeBeta_mono_step t hist:activeBeta t (runState hK t fun s=>hist s.castSucc)<=activeBeta (t+1) (runState hK (t+1) hist):=max_le_max (sqrt_le_sqrt (runState_U_mono hK t hist)) (bSeq_mono (by omega) (by omega))
lemma activeGamma_mono_step t hist i:activeGamma hK t (runState hK t fun s=>hist s.castSucc) i<=activeGamma hK (t+1) (runState hK (t+1) hist) i:=(activeGamma_valid hK (runState_valid hK (t+1) hist)).1 i
lemma activeBeta_zero hist:activeBeta 0 (runState hK 0 hist)=6:=by simp[activeBeta,runState,initState];rw[show sqrt 36=6 by rw[show (36:ℝ)=6^2 by norm_num,sqrt_sq (by norm_num)]];exact max_eq_left bSeq_one_lt_six.le
end
def policyPi (K:ℕ) (hK:2<=K):BanditPolicy K where
 prob t hist:=activePtilde hK t (runState hK t hist)
 prob_nonneg t hist i:=(mixDist_pos hK (p_ap0 hK (runState_valid hK t hist)) (epsSeq_pos (by omega)) ((epsSeq_le_quarter _).trans (by norm_num)) i).le
 prob_sum_one t hist:=mixDist_sum_one hK (p_ap1 hK (runState_valid hK t hist)) _
 prob_measurable t:=measurable_pi_lambda _ fun i=>(p_c.mul (p_mP hK t (measurable_runState_fields hK t) (runState_valid hK t) i)).add p_c
end
section
private abbrev fc_v (K:ℕ) := Fin K->ℝ
private lemma fc_le1 {K:ℕ} {p:fc_v K} (h0:∀ i,0<=p i) (h1:∑ i,p i=1) (i:Fin K):p i<=1 := h1 ▸ single_le_sum (fun j _=>h0 j) (mem_univ i)
def dTs (q p:ℝ):ℝ := 2*(-sqrt q+sqrt p+(q-p)/(2*sqrt p))
def dLB (q p:ℝ):ℝ := q/p-1-log (q/p)
lemma dTs_eq_sq_div {q p:ℝ} (hq:0<=q) (hp:0<p):dTs q p=(sqrt q-sqrt p)^2/sqrt p := by unfold dTs; field_simp [(sqrt_pos.mpr hp).ne']; nlinarith [mul_self_sqrt hp.le,mul_self_sqrt hq]
lemma dTs_nonneg {q p:ℝ} (hq:0<=q) (hp:0<p):0<=dTs q p := by rw [dTs_eq_sq_div hq hp]; exact div_nonneg (sq_nonneg _) (sqrt_nonneg _)
lemma dTs_self {p:ℝ} (hp:0<p):dTs p p=0 := by rw [dTs_eq_sq_div hp.le hp]; simp
lemma dLB_nonneg {q p:ℝ} (hq:0<q) (hp:0<p):0<=dLB q p := by unfold dLB; linarith [log_le_sub_one_of_pos (div_pos hq hp)]
lemma dLB_self {p:ℝ} (hp:0<p):dLB p p=0 := by unfold dLB; rw [div_self hp.ne',log_one]; ring
section
variable {K:ℕ}
def psiTs (p:fc_v K):ℝ := 2-2*∑ i,sqrt (p i)
def psiLB (g p:fc_v K):ℝ := -∑ i,g i*log (p i)
def psiTotal (b:ℝ) (g p:fc_v K):ℝ := b*psiTs p+psiLB g p
def bregmanPsi (b:ℝ) (g q p:fc_v K):ℝ := ∑ i,(b*dTs (q i) (p i)+g i*dLB (q i) (p i))
lemma psiTs_eq_neg_two_zPot (p:fc_v K):psiTs p=-2*zPot p := by unfold psiTs zPot; ring
lemma psiTs_nonpos {p:fc_v K} (h0:∀ i,0<=p i) (h1:∑ i,p i=1):psiTs p<=0 := by rw [psiTs_eq_neg_two_zPot]; linarith [zPot_nonneg h0 h1]
lemma bregmanPsi_nonneg {b:ℝ} (hb:0<=b) {g q p:fc_v K} (hg:∀ i,0<=g i) (hq:∀ i,0<q i) (hp:∀ i,0<p i):0<=bregmanPsi b g q p :=
 sum_nonneg fun i _=>add_nonneg (mul_nonneg hb (dTs_nonneg (hq i).le (hp i))) (mul_nonneg (hg i) (dLB_nonneg (hq i) (hp i)))
lemma bregmanPsi_self (b:ℝ) (g p:fc_v K) (hp:∀ i,0<p i):bregmanPsi b g p p=0 := sum_eq_zero fun i _=>by rw [dTs_self (hp i),dLB_self (hp i)]; ring
lemma ftrl_bregman_identity (hK:2<=K) (L:fc_v K) {b:ℝ} (hb:0<b) {g q:fc_v K} (hg:∀ i,0<=g i) (hq:∀ i,0<q i) (hq1:∑ i,q i=1):
  (∑ i,L i*q i+psiTotal b g q)-(∑ i,L i*ftrlDist hK L b g i+psiTotal b g (ftrlDist hK L b g))=bregmanPsi b g q (ftrlDist hK L b g) := by
 let p := ftrlDist hK L b g; let lam := ftrlLam hK L b g
 have hp:∀ i,0<p i := ftrlDist_pos hK L hb hg; have hs:∑ i,p i=1 := ftrlDist_sum_one hK L hb hg
 have hsh:∑ i,L i*(q i-p i)=∑ i,(L i-lam)*(q i-p i) := by
  have h0:∑ i,lam*(q i-p i)=0 := by rw [<- mul_sum,sum_sub_distrib,hq1,hs,sub_self,mul_zero]
  rw [<- add_zero (∑ i,(L i-lam)*(q i-p i)),<- h0,<- sum_add_distrib]; exact sum_congr rfl fun _ _=>by ring
 have hd:(∑ i,L i*q i+psiTotal b g q)-(∑ i,L i*p i+psiTotal b g p)=(∑ i,L i*(q i-p i))+∑ i,(b*(-2*sqrt (q i)+2*sqrt (p i))+g i*(-log (q i)+log (p i))) := by
  unfold psiTotal psiTs psiLB
  simp_rw [mul_sub,sum_sub_distrib,sum_add_distrib,<- mul_sum,mul_add,sum_add_distrib,<- mul_sum,mul_neg,sum_neg_distrib]; ring
 change (∑ i,L i*q i+psiTotal b g q)-(∑ i,L i*p i+psiTotal b g p)=bregmanPsi b g q p
 rw [hd,hsh,<- sum_add_distrib]; refine sum_congr rfl fun i _=>?_
 have hk:L i-lam=b/sqrt (p i)+g i/p i := (ftrlDist_kkt hK L hb hg i).symm
 rw [hk]; unfold dTs dLB; rw [log_div (hq i).ne' (hp i).ne']; field_simp [(hp i).ne',(sqrt_pos.mpr (hp i)).ne']; ring
lemma ftrl_is_minimizer (hK:2<=K) (L:fc_v K) {b:ℝ} (hb:0<b) {g q:fc_v K} (hg:∀ i,0<=g i) (hq:∀ i,0<q i) (hq1:∑ i,q i=1):
  ∑ i,L i*ftrlDist hK L b g i+psiTotal b g (ftrlDist hK L b g)<=∑ i,L i*q i+psiTotal b g q := by
 linarith [ftrl_bregman_identity hK L hb hg hq hq1,bregmanPsi_nonneg hb.le hg hq (ftrlDist_pos hK L hb hg)]
def stabObj (b:ℝ) (g p lhat u:fc_v K):ℝ := (∑ i,lhat i*(p i-u i))-bregmanPsi b g u p
def stabVal (b:ℝ) (g p lhat:fc_v K):ℝ := sSup {r:ℝ|∃ u:fc_v K,(∀ i,0<u i)/\(∑ i,u i=1)/\r=stabObj b g p lhat u}
lemma stabVal_bddAbove {b:ℝ} (hb:0<=b) {g p lhat:fc_v K} (hg:∀ i,0<=g i) (hp:∀ i,0<p i) (hp1:∑ i,p i=1):BddAbove {r:ℝ|∃ u:fc_v K,(∀ i,0<u i)/\(∑ i,u i=1)/\r=stabObj b g p lhat u} := by
 refine ⟨∑ i,|lhat i|,?_⟩; rintro r ⟨u,hu,hu1,rfl⟩
 have hl:∑ i,lhat i*(p i-u i)<=∑ i,|lhat i| := sum_le_sum fun i _=>(le_abs_self _).trans <| by
  rw [abs_mul]; refine (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) (abs_nonneg _)).trans_eq (mul_one _) <;>
   linarith [hp i,hu i,fc_le1 (fun j=>(hp j).le) hp1 i,fc_le1 (fun j=>(hu j).le) hu1 i]
 unfold stabObj; linarith [bregmanPsi_nonneg hb hg hu hp]
lemma stabObj_le_stabVal {b:ℝ} (hb:0<=b) {g p lhat u:fc_v K} (hg:∀ i,0<=g i) (hp:∀ i,0<p i) (hp1:∑ i,p i=1) (hu:∀ i,0<u i) (hu1:∑ i,u i=1):
  stabObj b g p lhat u<=stabVal b g p lhat := le_csSup (stabVal_bddAbove hb hg hp hp1) ⟨u,hu,hu1,rfl⟩
lemma stabVal_le {b:ℝ} {g p lhat:fc_v K} (hp:∀ i,0<p i) (hp1:∑ i,p i=1) {B:ℝ} (hB:∀ u:fc_v K,(∀ i,0<u i)->(∑ i,u i=1)->stabObj b g p lhat u<=B):stabVal b g p lhat<=B :=
 csSup_le ⟨stabObj b g p lhat p,p,hp,hp1,rfl⟩ fun _ ⟨u,hu,hu1,hr⟩=>hr ▸ hB u hu hu1
def estLoss (hK:2<=K) (t:ℕ) (st:PolicyState K) (o:Fin K×ℝ):fc_v K := fun i=>stepBaseline hK t+if i=o.1 then (o.2-stepBaseline hK t)/activePtilde hK t st i else 0
def penTs (hK:2<=K) {T:ℕ} (h:Fin T->Fin K×ℝ):ℝ :=
 let st:(t:ℕ)->t<=T->PolicyState K := fun t ht=>runState hK t fun s=>h ⟨s.1,Nat.lt_of_lt_of_le s.2 ht⟩
 2*activeBeta 0 (st 0 (Nat.zero_le T))*zPot (activeP hK 0 (st 0 (Nat.zero_le T)))+
 2*∑ t ∈ range (T-1),if ht:t+1<T then (activeBeta (t+1) (st (t+1) ht.le)-activeBeta t (st t (Nat.le_of_lt (Nat.lt_of_succ_lt ht))))*zPot (activeP hK (t+1) (st (t+1) ht.le)) else 0
theorem lemma2_ftrl_pathwise (hK:2<=K) {T:ℕ} (hT:1<=T) (h:Fin T->Fin K×ℝ) {q:fc_v K} (hq:∀ i,0<q i) (hq1:∑ i,q i=1):
  let st:(t:ℕ)->(ht:t<=T)->PolicyState K := fun t ht=>runState hK t fun s=>h ⟨s.1,Nat.lt_of_lt_of_le s.2 ht⟩
  let gT := activeGamma hK (T-1) (st (T-1) (Nat.sub_le T 1))
  ∑ t:Fin T,(∑ i,estLoss hK t.1 (st t.1 t.2.le) (h t) i*(activeP hK t.1 (st t.1 t.2.le) i-q i))<=
   psiLB gT q+penTs hK h+∑ t:Fin T,stabVal (activeBeta t.1 (st t.1 t.2.le)) (activeGamma hK t.1 (st t.1 t.2.le)) (activeP hK t.1 (st t.1 t.2.le)) (estLoss hK t.1 (st t.1 t.2.le) (h t)) := by
 intro st gT
 let bT := activeBeta (T-1) (st (T-1) (Nat.sub_le T 1))
 let bs t := if ht:t<T then activeBeta t (st t ht.le) else bT
 let gs t := if ht:t<T then activeGamma hK t (st t ht.le) else gT
 let Ls t := if ht:t<=T then (st t ht).Lhat else (st T le_rfl).Lhat
 let ps t := ftrlDist hK (Ls t) (bs t) (gs t)
 let e t := if ht:t<T then estLoss hK t (st t ht.le) (h ⟨t,ht⟩) else 0
 let d t := psiTotal (bs t) (gs t) (ps (t+1))-psiTotal (bs (t+1)) (gs (t+1)) (ps (t+1))
 let F t := ∑ i,Ls t i*ps t i+psiTotal (bs t) (gs t) (ps t)
 have hb t:0<bs t := by dsimp [bs]; split_ifs <;> exact lt_of_lt_of_le (by norm_num) (activeBeta_ge_six (runState_valid hK _ _).U_ge)
 have hg t i:0<=gs t i := by dsimp [gs]; split_ifs <;> exact (activeGamma_valid hK (runState_valid hK _ _)).2.2.2.1 i
 have hp t := ftrlDist_pos hK (Ls t) (hb t) (hg t); have hps t := ftrlDist_sum_one hK (Ls t) (hb t) (hg t)
 have hpe t (ht:t<T):ps t=activeP hK t (st t ht.le) := by simp [ps,Ls,bs,gs,ht,ht.le,activeP]
 have hLs t (ht:t<T) i:Ls (t+1) i=Ls t i+e t i := by simp only [Ls,e,dif_pos ht,dif_pos ht.le,dif_pos (Nat.succ_le_of_lt ht)]; rfl
 have hstep t (ht:t<T):(∑ i,e t i*ps t i)+(F t-F (t+1))<=stabVal (bs t) (gs t) (ps t) (e t)+d t := by
  have h1 := ftrl_bregman_identity hK (Ls t) (hb t) (hg t) (hp (t+1)) (hps (t+1))
  have h2 := stabObj_le_stabVal (hb t).le (hg t) (hp t) (hps t) (hp (t+1)) (hps (t+1)) (lhat:=e t)
  have h3:∑ i,Ls (t+1) i*ps (t+1) i=(∑ i,Ls t i*ps (t+1) i)+(∑ i,e t i*ps t i)-∑ i,e t i*(ps t i-ps (t+1) i) := by
   simp_rw [hLs t ht,add_mul,mul_sub,sum_add_distrib,sum_sub_distrib]; ring
  unfold stabObj at h2; dsimp only [F,d]; linarith
 have hsum:(∑ t ∈ range T,∑ i,e t i*ps t i)+(F 0-F T)<=(∑ t ∈ range T,stabVal (bs t) (gs t) (ps t) (e t))+∑ t ∈ range T,d t := by
  rw [show F 0-F T=∑ t ∈ range T,(F t-F (t+1)) by linarith [sum_range_sub' F T],<- sum_add_distrib,<- sum_add_distrib]
  exact sum_le_sum fun t ht=>hstep t (mem_range.mp ht)
 have hLT i:Ls T i=∑ t:Fin T,e t.1 i := by
  rw [Fin.sum_univ_eq_sum_range (f:=fun t=>e t i)]
  suffices ∀ n ≤ T,Ls n i=∑ t ∈ range n,e t i from this T le_rfl
  intro n; induction n with
  | zero => intro _; simp [Ls,st,runState,initState]
  | succ n ih => intro hn; rw [sum_range_succ,<- ih (Nat.le_of_succ_le hn)]; exact hLs n (Nat.lt_of_succ_le hn) i
 have hFT:F T<=∑ i,Ls T i*q i+psiTotal bT gT q := by
  have hm := ftrl_is_minimizer hK (Ls T) (hb T) (hg T) hq hq1
  dsimp only [F,ps]; simp only [bs,gs,lt_irrefl,↓reduceDIte] at hm ⊢; exact hm
 have hT0:0<T := hT
 have hF0:F 0=-2*activeBeta 0 (st 0 (Nat.zero_le T))*zPot (activeP hK 0 (st 0 (Nat.zero_le T))) := by
  have hg0 i:gs 0 i=0 := by simp only [gs,dif_pos hT0]; have := mStar_ge_six hK; exact (activeGamma_valid hK (runState_valid hK 0 _)).2.1 (by rw [epochOf_one]; omega) i
  have hL0 i:Ls 0 i=0 := by simp [Ls,st,runState,initState]
  dsimp only [F]; simp only [hL0,zero_mul,sum_const_zero,zero_add,psiTotal,psiLB,hg0,neg_zero,add_zero,psiTs_eq_neg_two_zPot,hpe 0 hT0,bs,dif_pos hT0]; ring
 have hpsiT:psiTotal bT gT q<=psiLB gT q := by
  unfold psiTotal; have := hb T; simp only [bs,lt_irrefl,↓reduceDIte] at this; nlinarith [psiTs_nonpos (fun i=>(hq i).le) hq1]
 have hreg:∑ t ∈ range T,d t<=2*∑ t ∈ range (T-1),if ht:t+1<T then (activeBeta (t+1) (st (t+1) ht.le)-activeBeta t (st t (Nat.le_of_lt (Nat.lt_of_succ_lt ht))))*zPot (activeP hK (t+1) (st (t+1) ht.le)) else 0 := by
  conv_lhs => rw [show T=(T-1)+1 by omega,sum_range_succ]
  have hz:d (T-1)=0 := by simp only [d,bs,gs,dif_pos (show T-1<T by omega),dif_neg (show ¬T-1+1<T by omega)]; exact sub_self _
  rw [hz,add_zero,mul_sum]; refine sum_le_sum fun t hm=>?_
  have ht1:t+1<T := by have := mem_range.mp hm; omega
  have ht0 := Nat.lt_of_succ_lt ht1; rw [dif_pos ht1]; dsimp only [d]; unfold psiTotal psiLB; rw [psiTs_eq_neg_two_zPot]
  have hlb:∑ i,(gs (t+1) i-gs t i)*log (ps (t+1) i)<=0 := sum_nonpos fun i _=>
   mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr <| by simp only [gs,dif_pos ht0,dif_pos ht1]; exact activeGamma_mono_step hK t (fun s=>h ⟨s.1,Nat.lt_of_lt_of_le s.2 ht1.le⟩) i)
    (log_nonpos (hp (t+1) i).le (fc_le1 (fun j=>(hp (t+1) j).le) (hps (t+1)) i))
  simp_rw [sub_mul,sum_sub_distrib] at hlb; rw [<- hpe (t+1) ht1]; simp only [bs,dif_pos ht0,dif_pos ht1]; linarith
 rw [<- Fin.sum_univ_eq_sum_range,<- Fin.sum_univ_eq_sum_range] at hsum
 simp only [bs,gs,e,dif_pos (Fin.is_lt _),hpe _ (Fin.is_lt _)] at hsum
 have hq_s:(∑ t:Fin T,∑ i,estLoss hK t.1 (st t.1 t.2.le) (h t) i*q i)=∑ i,Ls T i*q i := by rw [sum_comm]; simp [hLT,sum_mul,e]
 unfold penTs; simp_rw [mul_sub,sum_sub_distrib]; linarith
end
lemma lemma3_tsallis_dual {p β y u:ℝ} (hp:0<p) (hu:0<u) (hd:0<β+y*sqrt p):y*(p-u)-β*dTs u p<=y^2*(p*sqrt p)/(β+y*sqrt p) := by
 rw [dTs_eq_sq_div hu.le hp]; set r := sqrt p; set s := sqrt u; set D := β+y*r
 have hr:0<r := sqrt_pos.mpr hp; rw [<- sq_sqrt hp.le,<- sq_sqrt hu.le]
 have hnn:0<=(D*s-β*r)^2/(D*r) := div_nonneg (sq_nonneg _) (mul_pos hd hr).le
 have hid:y^2*(r^2*r)/D-(y*(r^2-s^2)-β*((s-r)^2/r))=(D*s-β*r)^2/(D*r) := by field_simp [hd.ne',hr.ne']; dsimp only [D]; ring
 linarith
lemma lemma3_lb_dual {p γ y u:ℝ} (hp:0<p) (hg:0<γ) (hu:0<u) (hx:-1<p*y/γ):y*(p-u)-γ*dLB u p<=γ*(p*y/γ-log (1+p*y/γ)) := by
 set x := p*y/γ; have h1:0<1+x := by linarith
 have hl := log_le_sub_one_of_pos (mul_pos h1 (div_pos hu hp)); rw [log_mul h1.ne' (div_pos hu hp).ne'] at hl
 have hm:y*(p-u)=γ*x*(1-u/p) := by dsimp only [x]; field_simp [hg.ne',hp.ne']
 unfold dLB; rw [hm]; nlinarith
private lemma fc_mvt {f f':ℝ->ℝ} (a:ℝ) (ha:0<=a) (h0:f 0=0) (hd:∀ t ∈ Set.Icc 0 a,HasDerivAt f (f' t) t) (hn:∀ t ∈ Set.Icc 0 a,0<=f' t):0<=f a := by
 rcases ha.eq_or_lt with rfl | hp; . linarith
 obtain ⟨c,hc,hs⟩ := exists_hasDerivAt_eq_slope f f' hp (fun t ht=>(hd t ht).continuousAt.continuousWithinAt) (fun t ht=>hd t ⟨ht.1.le,ht.2.le⟩)
 rw [h0,sub_zero,sub_zero,eq_div_iff hp.ne'] at hs; rw [<- hs]; exact mul_nonneg (hn c ⟨hc.1.le,hc.2.le⟩) ha
lemma lemma3_log_taylor {x:ℝ} (hx:|x|<=1/4):x-log (1+x)<=x^2/2*(1+|x|) := by
 rw [abs_le] at hx; by_cases h0:0<=x
 . have hf := fc_mvt x h0 (f:=fun t=>t^2/2-(t-log (1+t))) (f':=fun t=>t^2/(1+t)) (by simp)
    (fun t ht=>by have ht1:1+t≠0 := by linarith [ht.1]
                  convert ((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_id t).sub ((hasDerivAt_log ht1).comp t ((hasDerivAt_const t 1).add (hasDerivAt_id t)))) using 1; field_simp [ht1]; ring)
    (fun t ht=>div_nonneg (sq_nonneg t) (by linarith [ht.1]))
   have:0<=x^2/2*|x| := by positivity
   linarith
 . push_neg at h0; rw [abs_of_neg h0]; set a := -x
   have hg := fc_mvt a (by linarith) (f:=fun t=>t^2/2+t^3/2+t+log (1-t)) (f':=fun t=>t^2*(1-3*t)/(2*(1-t))) (by simp)
    (fun t ht=>by have ht1:1-t≠0 := by linarith [ht.2,hx.1]
                  convert ((((hasDerivAt_pow 2 t).div_const 2).add ((hasDerivAt_pow 3 t).div_const 2)).add (hasDerivAt_id t)).add ((hasDerivAt_log ht1).comp t ((hasDerivAt_const t 1).sub (hasDerivAt_id t))) using 1; field_simp [ht1]; ring)
    (fun t ht=>div_nonneg (mul_nonneg (sq_nonneg t) (by linarith [ht.2,hx.1])) (by linarith [ht.2,hx.1]))
   rw [show 1+x=1-a by dsimp [a]; ring,show x^2=a^2 by dsimp [a]; ring]; linarith
section
variable {K:ℕ} {p:fc_v K} (hp0:∀ i,0<=p i) (hp1:∑ i,p i=1)
include hp0 hp1
lemma lemma4_zPot_ge_half_tail {i0:Fin K} (hmax:∀ i,p i<=p i0):(1/2)*∑ i ∈ univ.erase i0,sqrt (p i)<=zPot p := by
 have h1:1-p i0=∑ i ∈ univ.erase i0,p i := by linarith [add_sum_erase univ p (mem_univ i0)]
 have h2:∑ i ∈ univ.erase i0,p i<=sqrt (p i0)*∑ i ∈ univ.erase i0,sqrt (p i) := by rw [mul_sum]; exact sum_le_sum fun i _=>by nlinarith [mul_self_sqrt (hp0 i),sqrt_le_sqrt (hmax i),sqrt_nonneg (p i)]
 have hd:0<1+sqrt (p i0) := by linarith [sqrt_nonneg (p i0)]
 have h3:1-sqrt (p i0)=(1-p i0)/(1+sqrt (p i0)) := by field_simp [hd.ne']; linarith [sq_sqrt (hp0 i0)]
 have h4:sqrt (p i0)/(1+sqrt (p i0))<=1/2 := by rw [div_le_div_iff₀ hd (by norm_num)]; linarith [sqrt_le_one.mpr (fc_le1 hp0 hp1 i0)]
 have h5:1-sqrt (p i0)<=(1/2)*∑ i ∈ univ.erase i0,sqrt (p i) := by rw [h3,h1]; exact (div_le_div_of_nonneg_right h2 hd.le).trans <| by rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right h4 (sum_nonneg fun _ _=>sqrt_nonneg _)
 unfold zPot; linarith [add_sum_erase univ (fun i=>sqrt (p i)) (mem_univ i0)]
lemma lemma4_sum_sqrt_le_of_max_lt_half (hlt:∀ i,p i<1/2):∑ i,sqrt (p i)<=(2+sqrt 2)*zPot p := by
 have hs:sqrt 2<=∑ i,sqrt (p i) := by
  rw [<- mul_one (sqrt 2),<- hp1,mul_sum]; refine sum_le_sum fun i _=>?_
  have h := sqrt_le_sqrt (show (sqrt 2*p i)^2<=sqrt (p i)^2 by rw [mul_pow,sq_sqrt (by norm_num),sq_sqrt (hp0 i)]; nlinarith [hp0 i,hlt i])
  rwa [sqrt_sq (mul_nonneg (sqrt_nonneg _) (hp0 i)),sqrt_sq (sqrt_nonneg _)] at h
 unfold zPot; nlinarith [mul_self_sqrt (by norm_num:(0:ℝ)<=2),sqrt_nonneg 2]
lemma lemma4_zPot_le_tail (j:Fin K):zPot p<=∑ i ∈ univ.erase j,sqrt (p i) := by unfold zPot; linarith [add_sum_erase univ (fun i=>sqrt (p i)) (mem_univ j),sqrt_le_one.mpr (fc_le1 hp0 hp1 j)]
lemma lemma4_tail_le_sqrt_K_mul (j:Fin K):∑ i ∈ univ.erase j,sqrt (p i)<=sqrt K*sqrt (1-p j) := by
 have hcs := sum_mul_sq_le_sq_mul_sq (univ.erase j) (fun i=>sqrt (p i)) (fun _=>(1:ℝ))
 simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at hcs
 have ht:∑ i ∈ univ.erase j,sqrt (p i)^2=1-p j := by have := add_sum_erase univ p (mem_univ j); rw [sum_congr rfl fun i _=>sq_sqrt (hp0 i)]; linarith
 have hc:((univ.erase j).card:ℝ)<=K := by exact_mod_cast (card_le_card (erase_subset _ _)).trans_eq (by simp)
 rw [ht] at hcs
 have hrt := sqrt_le_sqrt (show (∑ i ∈ univ.erase j,sqrt (p i))^2<=K*(1-p j) by nlinarith [fc_le1 hp0 hp1 j])
 rwa [sqrt_sq (sum_nonneg fun _ _=>sqrt_nonneg _),sqrt_mul (Nat.cast_nonneg K)] at hrt
end
lemma lemma4_simplex_shift {K:ℕ} {p g:fc_v K} (hp0:∀ i,0<=p i) (hp1:∑ i,p i=1) (hg:∀ i,0<g i) (k:Fin K):
  let v:fc_v K := fun i=>(p i)^2/g i
  let V:ℝ := ∑ j,v j
  ∑ i,(p i/g i)*(1-v i/V)<=∑ i ∈ univ.erase k,(p i/g i)*(1+(1/2)*sqrt (g i/g k)) := by
 intro v V; let U := univ.erase k
 have hvn i:0<=v i := div_nonneg (sq_nonneg _) (hg i).le
 have hV:0<V := by
  obtain ⟨i0,hi0⟩:∃ i,0<p i := by by_contra h; push_neg at h; linarith [sum_eq_zero (s:=univ) fun i _=>le_antisymm (h i) (hp0 i)]
  exact (div_pos (sq_pos_of_pos hi0) (hg i0)).trans_le (single_le_sum (fun j _=>hvn j) (mem_univ i0))
 rw [<- add_sum_erase univ (fun i=>(p i/g i)*(1-v i/V)) (mem_univ k)]; simp_rw [mul_add,mul_one,sum_add_distrib]
 have hstar:(p k/g k)*(1-v k/V)<=∑ j ∈ U,(p j/g j)*((1/2)*sqrt (g j/g k)) := by
  rw [show 1-v k/V=(∑ j ∈ U,v j)/V by have := add_sum_erase univ v (mem_univ k); field_simp [hV.ne']; linarith,mul_div_assoc',mul_sum,sum_div]
  refine sum_le_sum fun j hj=>?_
  by_cases hz:p k=0\/p j=0
  . rcases hz with h0 | h0
    . simp [h0]; exact mul_nonneg (div_nonneg (hp0 j) (hg j).le) (mul_nonneg (by norm_num) (sqrt_nonneg _))
    . simp [v,h0]
  . push_neg at hz
    have hpk := lt_of_le_of_ne (hp0 k) (Ne.symm hz.1); have hpj := lt_of_le_of_ne (hp0 j) (Ne.symm hz.2)
    have hvk := div_pos (sq_pos_of_pos hpk) (hg k); have hvj := div_pos (sq_pos_of_pos hpj) (hg j)
    have hp2:v k+v j<=V := by rw [<- sum_pair (mem_erase.mp hj).1.symm]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _=>hvn _
    have ham:2*sqrt (v k*v j)<=V := by rw [sqrt_mul hvk.le]; nlinarith [sq_nonneg (sqrt (v k)-sqrt (v j)),sq_sqrt hvk.le,sq_sqrt hvj.le]
    have hrt:sqrt (v k*v j)=p k*p j/sqrt (g k*g j) := by rw [show v k*v j=(p k*p j)^2/(g k*g j) by dsimp [v]; ring,sqrt_div (sq_nonneg _),sqrt_sq (mul_nonneg (hp0 k) (hp0 j))]
    refine (div_le_div_of_nonneg_left (mul_nonneg (div_nonneg (hp0 k) (hg k).le) (hvn j)) (by positivity) ham).trans_eq ?_
    rw [hrt,sqrt_mul (hg k).le,sqrt_div (hg j).le]; dsimp only [v]
    field_simp [hpk.ne',hpj.ne',(hg k).ne',(hg j).ne',(sqrt_pos.mpr (hg k)).ne',(sqrt_pos.mpr (hg j)).ne']
    nlinarith [mul_self_sqrt (hg k).le,mul_self_sqrt (hg j).le]
 have htail:∑ i ∈ U,(p i/g i)*(1-v i/V)<=∑ i ∈ U,(p i/g i) := sum_le_sum fun i _=>mul_le_of_le_one_right (div_nonneg (hp0 i) (hg i).le) (by linarith [div_nonneg (hvn i) hV.le])
 linarith
end
section
private lemma adv_k0 {K : ℕ} (hK : 2 ≤ K) : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
private lemma adv_β6 {K t : ℕ} {hK : 2 ≤ K} {st : PolicyState K} (hv : ValidState hK t st) : 6 ≤ activeBeta t st := activeBeta_ge_six hv.U_ge
private lemma adv_β0 {K t : ℕ} {hK : 2 ≤ K} {st : PolicyState K} (hv : ValidState hK t st) : 0 < activeBeta t st := lt_of_lt_of_le (by norm_num) (adv_β6 hv)
private lemma adv_ml {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := mul_le_mul_of_nonneg_left h hc
private lemma adv_mr {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := mul_le_mul_of_nonneg_right h hc
lemma estLoss_unbiased {K : ℕ} (hK : 2 ≤ K) {t : ℕ} {st : PolicyState K} (hv : ValidState hK t st) (ℓ : Fin K → ℝ) (i : Fin K) :
 ∑ j : Fin K, activePtilde hK t st j * estLoss hK t st (j, ℓ j) i = ℓ i := by
 have g := (activeGamma_valid hK hv).2.2.2.1; have b := adv_β0 hv; have p0 := ftrlDist_nonneg hK st.Lhat b g
 have pt : ∀ j, 0 < activePtilde hK t st j := fun j => mixDist_pos hK p0 (epsSeq_pos (r := t + 1) (by omega)) ((epsSeq_le_quarter _).trans (by norm_num)) j
 have ps : ∑ j, activePtilde hK t st j = 1 := mixDist_sum_one hK (ftrlDist_sum_one hK st.Lhat b g) _
 unfold estLoss; simp only [mul_add, sum_add_distrib, ← sum_mul, ps, one_mul]
 rw [sum_eq_single i (fun j _ h => by simp [h.symm]) (fun h => absurd (mem_univ i) h), if_pos rfl, mul_div_cancel₀ _ (pt i).ne']; ring
lemma mixDist_loss_excess {K : ℕ} (hK : 2 ≤ K) {p ℓ : Fin K → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hℓ : ∀ i, ℓ i ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε0 : 0 ≤ ε) :
 ∑ i : Fin K, mixDist p ε i * ℓ i ≤ (∑ i : Fin K, p i * ℓ i) + ε := by
 have h1 : ∀ i, mixDist p ε i * ℓ i = (p i * ℓ i - ε * (p i * ℓ i)) + (ε / K) * ℓ i := fun i => by unfold mixDist; ring
 simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum]; have := mul_nonneg hε0 (sum_nonneg (s := univ) fun i _ => mul_nonneg (hp0 i) (hℓ i).1)
 have h2 : (ε / K) * ∑ i, ℓ i ≤ ε := (adv_ml (sum_le_sum fun i _ => (hℓ i).2) (by positivity)).trans (by simp [div_mul_cancel₀ _ (adv_k0 hK).ne'])
 linarith
lemma stabObj_shift {K : ℕ} (β : ℝ) (γ p lhat u : Fin K → ℝ) (hp1 : ∑ i, p i = 1) (hu1 : ∑ i, u i = 1) (c : ℝ) :
 stabObj β γ p lhat u = ∑ i : Fin K, ((lhat i - c) * (p i - u i) - (β * dTs (u i) (p i) + γ i * dLB (u i) (p i))) := by
 unfold stabObj bregmanPsi; rw [sum_sub_distrib]; congr 1
 rw [← sub_zero (∑ i, lhat i * (p i - u i)), ← show ∑ i : Fin K, c * (p i - u i) = 0 by rw [← mul_sum, sum_sub_distrib, hp1, hu1, sub_self, mul_zero], ← sum_sub_distrib]
 exact sum_congr rfl fun i _ => by ring
lemma p_div_mixDist_le {K : ℕ} (hK : 2 ≤ K) {p : Fin K → ℝ} (hp0 : ∀ i, 0 ≤ p i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (i : Fin K) :
 p i / mixDist p ε i ≤ 1 / (1 - ε) := by
 rw [div_le_div_iff₀ (mixDist_pos hK hp0 hε0 hε1.le i) (by linarith)]; unfold mixDist; nlinarith [div_nonneg hε0.le (adv_k0 hK).le]
private lemma adv_tsallis_step {pi u β γi y d : ℝ} (hp : 0 < pi) (hu : 0 < u) (hγ : 0 ≤ γi) (hd : 0 < d) (hle : d ≤ β + y * sqrt pi) :
 y * (pi - u) - (β * dTs u pi + γi * dLB u pi) ≤ y ^ 2 * (pi * sqrt pi) / d :=
 (sub_le_sub_left (le_add_of_nonneg_right (mul_nonneg hγ (dLB_nonneg hu hp))) _).trans <| (lemma3_tsallis_dual hp hu (hd.trans_le hle)).trans (div_le_div_of_nonneg_left (by positivity) hd hle)
private lemma adv_ratio_le {K : ℕ} (hK : 2 ≤ K) {p : Fin K → ℝ} (hp0 : ∀ i, 0 ≤ p i) {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (i : Fin K) :
 p i / mixDist p ε i ≤ 4 / 3 := (p_div_mixDist_le hK hp0 hε0 (by linarith) i).trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
lemma lemma5_case2_diag {K : ℕ} (hK : 2 ≤ K) {p : Fin K → ℝ} (hp : ∀ i, 0 < p i)
 {β γi ε d : ℝ} (hβ : 6 ≤ β) (hγ : 4 ≤ γi) (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
 (hd : |d| ≤ 1 / 2) (i : Fin K) :
 ∀ u : ℝ, 0 < u →
  mixDist p ε i * ((d / mixDist p ε i) * (p i - u) - (β * dTs u (p i) + γi * dLB u (p i))) ≤
   sqrt (p i) / (2 * β) := by
 intro u hu; set a := p i; set b := mixDist p ε i; set s := sqrt a
 have ha := hp i; have hb := mixDist_pos hK (fun j => (hp j).le) hε0 (by linarith only [hε4]) i
 have r : a / b ≤ 4 / 3 := adv_ratio_le hK (fun j => (hp j).le) hε0 hε4 i
 have d2 : d ^ 2 ≤ 1 / 4 := by nlinarith only [(abs_le.mp hd).1, (abs_le.mp hd).2]
 have b0 : 0 < β := by linarith only [hβ]
 have dp : d ^ 2 * (a / b) ≤ 1 / 3 := by nlinarith only [d2, r, div_nonneg ha.le hb.le]
 have sb := div_nonneg (sqrt_nonneg a) b0.le
 by_cases hbig : 4 / β ^ 2 ≤ a
 · have sq : 2 / β ≤ s := (le_sqrt (by positivity) ha.le).mpr (by rwa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num])
   have hy : |d / b| * s ≤ β / 3 := by
    have sp : 0 < s := sqrt_pos.mpr ha; rw [abs_div, abs_of_pos hb]
    have h1 : |d| / b * s = |d| * (a / b) / s := by
     calc |d| / b * s = |d| * (s * s) / (b * s) := by field_simp [hb.ne', sp.ne']
     _ = _ := by rw [mul_self_sqrt ha.le]; ring
    rw [h1, div_le_iff₀ sp]
    have e23 : (2 / 3 : ℝ) = (β / 3) * (2 / β) := by field_simp [b0.ne']
    nlinarith only [hd, r, sq, b0, e23, div_nonneg ha.le hb.le, abs_nonneg d]
   have dn : 2 * β / 3 ≤ β + (d / b) * s := by
    have := neg_abs_le ((d / b) * s); rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)] at this; linarith only [this, hy]
   have ts := adv_ml (adv_tsallis_step ha hu (by linarith only [hγ] : 0 ≤ γi) (by positivity) dn) hb.le
   have eq : b * ((d / b) ^ 2 * (a * s) / (2 * β / 3)) = (d ^ 2 * (a / b)) * (3 / 2) * (s / β) := by field_simp [hb.ne', b0.ne']
   nlinarith only [ts, eq, dp, sb, show s / (2 * β) = (1 / 2) * (s / β) by ring]
 · push_neg at hbig
   have sq : s < 2 / β := (sqrt_lt' (by positivity)).mpr (by rwa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num])
   set x := a * (d / b) / γi
   have hx : |x| ≤ 1 / 6 := by
    rw [show x = (a / b) * d / γi by dsimp [x]; ring, abs_div, abs_mul, abs_of_pos (div_pos ha hb), abs_of_pos (by linarith only [hγ] : 0 < γi), div_le_iff₀ (by linarith only [hγ])]
    nlinarith only [r, hd, hγ, abs_nonneg d, div_nonneg ha.le hb.le]
   have x4 : |x| ≤ 1 / 4 := hx.trans (by norm_num)
   have hs : (d / b) * (a - u) - (β * dTs u a + γi * dLB u a) ≤ γi * (x ^ 2 / 2 * (7 / 6)) :=
    (sub_le_sub_left (le_add_of_nonneg_left (mul_nonneg b0.le (dTs_nonneg hu.le ha))) _).trans <|
     (lemma3_lb_dual ha (by linarith only [hγ]) hu (by linarith only [(abs_le.mp x4).1])).trans <|
      adv_ml ((lemma3_log_taylor x4).trans (adv_ml (show 1 + |x| ≤ 7 / 6 by linarith only [hx]) (by positivity))) (by linarith only [hγ])
   have xp : b * (γi * (x ^ 2 / 2 * (7 / 6))) = (7 / 12) * (d ^ 2 * (a / b)) * (a / γi) := by dsimp [x]; field_simp [hb.ne', (by linarith only [hγ] : γi ≠ 0)]; ring
   have h3 := mul_le_mul (adv_ml dp (by norm_num : (0 : ℝ) ≤ 7 / 12)) (div_le_div_of_nonneg_left ha.le zero_lt_four hγ) (div_nonneg ha.le (by linarith only [hγ])) (by norm_num)
   have a2 : a ≤ (2 / β) * s := (mul_self_sqrt ha.le).symm.trans_le (adv_mr sq.le (sqrt_nonneg _))
   have h4 : b * ((d / b) * (a - u) - (β * dTs u a + γi * dLB u a)) ≤ (7 / 144) * a := ((adv_ml hs hb.le).trans_eq xp).trans (h3.trans_eq (by ring))
   exact h4.trans (((adv_ml a2 (by norm_num : (0 : ℝ) ≤ 7 / 144)).trans_eq (by ring)).trans ((adv_mr (by norm_num : (7 / 72 : ℝ) ≤ 1 / 2) sb).trans_eq (by ring)))
theorem lemma5_adv_stability {K : ℕ} (hK : 2 ≤ K) {t : ℕ} {st : PolicyState K}
 (hv : ValidState hK t st) {ℓ : Fin K → ℝ} (hℓ : ∀ i, ℓ i ∈ Set.Icc (0 : ℝ) 1) :
 ∑ j : Fin K, activePtilde hK t st j *
  stabVal (activeBeta t st) (activeGamma hK t st) (activeP hK t st) (estLoss hK t st (j, ℓ j)) ≤
 7 * zPot (activeP hK t st) / activeBeta t st := by
 set β := activeBeta t st; set γ := activeGamma hK t st; set p := activeP hK t st
 set pt := activePtilde hK t st; set B := stepBaseline hK t; let L (j : Fin K) := estLoss hK t st (j, ℓ j)
 have g := activeGamma_valid hK hv; have b6 : 6 ≤ β := adv_β6 hv; have b0 : 0 < β := adv_β0 hv
 have g0 : ∀ i, 0 ≤ γ i := g.2.2.2.1; have hp : ∀ i, 0 < p i := ftrlDist_pos hK st.Lhat b0 g0
 have p0 := fun i => (hp i).le; have p1 : ∑ i, p i = 1 := ftrlDist_sum_one hK st.Lhat b0 g0
 have e0 := epsSeq_pos (r := t + 1) (by omega); have e4 := epsSeq_le_quarter (t + 1)
 have pt0 : ∀ i, 0 < pt i := fun i => mixDist_pos hK p0 e0 (by linarith only [e4]) i
 have nn : ∀ i u, 0 < u → 0 ≤ β * dTs u (p i) + γ i * dLB u (p i) := fun i u hu =>
  add_nonneg (mul_nonneg b0.le (dTs_nonneg hu.le (hp i))) (mul_nonneg (g0 i) (dLB_nonneg hu (hp i)))
 have dg : ∀ i u, 0 < u → pt i * (((ℓ i - B) / pt i) * (p i - u) - (β * dTs u (p i) + γ i * dLB u (p i))) ≤ (4 / 3) * sqrt (p i) / β := fun i u hu => by
  set s := sqrt (p i); have sb := div_nonneg (sqrt_nonneg (p i)) b0.le; have e43 : (4 / 3) * s / β = (4 / 3) * (s / β) := by ring
  by_cases hc : epochOf (t + 1) < mStar K hK
  · rw [show B = 0 from if_pos hc, sub_zero]
    have dn : β ≤ β + (ℓ i / pt i) * s := by linarith only [mul_nonneg (div_nonneg (hℓ i).1 (pt0 i).le) (sqrt_nonneg (p i))]
    have ts := adv_ml (adv_tsallis_step (hp i) hu (g0 i) b0 dn) (pt0 i).le
    have eq : pt i * ((ℓ i / pt i) ^ 2 * (p i * s) / β) = (ℓ i) ^ 2 * (p i / pt i) * (s / β) := by field_simp [(pt0 i).ne', b0.ne']
    have lr : (ℓ i) ^ 2 * (p i / pt i) ≤ 4 / 3 := by simpa using mul_le_mul (show (ℓ i) ^ 2 ≤ 1 by nlinarith only [(hℓ i).1, (hℓ i).2]) (adv_ratio_le hK p0 e0 e4 i) (div_nonneg (p0 i) (pt0 i).le) (by norm_num)
    exact (ts.trans_eq eq).trans ((adv_mr lr sb).trans_eq e43.symm)
  · rw [show B = 1 / 2 from if_neg hc]
    have hd : |ℓ i - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [(hℓ i).1], by linarith only [(hℓ i).2]⟩
    have h1 : pt i * (((ℓ i - 1 / 2) / pt i) * (p i - u) - (β * dTs u (p i) + γ i * dLB u (p i))) ≤ s / (2 * β) :=
     lemma5_case2_diag hK hp b6 (g.2.2.1 (not_lt.mp hc) i).1 e0 e4 hd i u hu
    exact h1.trans (((show s / (2 * β) = (1 / 2) * (s / β) by ring).trans_le (adv_mr (by norm_num : (1 / 2 : ℝ) ≤ 4 / 3) sb)).trans_eq e43.symm)
 have pr : ∀ j, pt j * stabVal β γ p (L j) ≤ (4 / 3) * sqrt (p j) / β := fun j => by
  rw [← le_div_iff₀' (pt0 j)]; refine stabVal_le hp p1 fun u hu hu1 => ?_
  rw [stabObj_shift β γ p _ u p1 hu1 B]
  refine (sum_le_sum fun i _ => show _ ≤ if i = j then ((4 / 3) * sqrt (p j) / β) / pt j else 0 from ?_).trans (by simp)
  by_cases h : i = j
  · subst h; rw [if_pos rfl, le_div_iff₀' (pt0 i)]; simpa [L, estLoss, B, pt] using dg i (u i) (hu i)
  · simp [L, estLoss, B, h]; linarith only [nn i (u i) (hu i)]
 obtain ⟨i0, _, hi0⟩ := exists_mem_eq_sup' (⟨⟨0, by omega⟩, mem_univ _⟩ : (univ : Finset (Fin K)).Nonempty) p
 have mx : ∀ i, p i ≤ p i0 := fun i => by rw [← hi0]; exact le_sup' p (mem_univ i)
 have z0 := zPot_nonneg p0 p1
 by_cases sub : p i0 < 1 / 2
 · have s2 : sqrt 2 < 1.5 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
   have h1 := (sum_le_sum (s := univ) fun j _ => pr j).trans_eq (by rw [← sum_div, ← mul_sum])
   have h2 := lemma4_sum_sqrt_le_of_max_lt_half p0 p1 fun i => (mx i).trans_lt sub
   exact h1.trans (div_le_div_of_nonneg_right (show (4 / 3) * ∑ j, sqrt (p j) ≤ 7 * zPot p by nlinarith only [h2, s2, z0]) b0.le)
 · push_neg at sub; set S := univ.erase i0; set d0 := ℓ i0 - B; set c0 := B + d0 / pt i0; set y := -(d0 / pt i0)
   have pti0 : 3 / 8 ≤ pt i0 := by unfold pt activePtilde mixDist; nlinarith only [sub, e4, div_nonneg e0.le (adv_k0 hK).le]
   have hd0 : |d0| ≤ 1 := by unfold d0 B stepBaseline; rw [abs_le]; split_ifs <;> constructor <;> linarith only [(hℓ i0).1, (hℓ i0).2]
   have d02 : d0 ^ 2 ≤ 1 := by nlinarith only [(abs_le.mp hd0).1, (abs_le.mp hd0).2]
   have pi0 : pt i0 * stabVal β γ p (L i0) ≤ ∑ i ∈ S, 2 * sqrt (p i) / β := by
    rw [← le_div_iff₀' (pt0 i0)]; refine stabVal_le hp p1 fun u hu hu1 => ?_
    rw [stabObj_shift β γ p _ u p1 hu1 c0, ← add_sum_erase univ _ (mem_univ i0), sum_div]
    refine (add_le_add (show _ ≤ (0 : ℝ) by simp [L, estLoss, c0, B, pt, d0]; linarith only [nn i0 (u i0) (hu i0)])
     (sum_le_sum fun i hi => ?_)).trans_eq (zero_add _)
    set s := sqrt (p i); rw [show L i0 i - c0 = y by simp [L, estLoss, c0, y, B, pt, (mem_erase.mp hi).1]]
    have hpi : p i ≤ 1 / 2 := by linarith only [add_sum_erase univ p (mem_univ i0), single_le_sum (fun k _ => p0 k) hi, p1, sub]
    have hsq : s ≤ 3 / 4 := (sqrt_le_left (by norm_num)).mpr (by linarith only [hpi])
    have hy : |y| * s ≤ 2 := by
     rw [abs_neg, abs_div, abs_of_pos (pt0 i0)]
     linarith only [mul_le_mul ((div_le_iff₀ (pt0 i0)).mpr (by linarith only [hd0, pti0] : |d0| ≤ 8 / 3 * pt i0)) hsq (sqrt_nonneg _) (by norm_num)]
    have dn : 2 * β / 3 ≤ β + y * s := by
     have := neg_abs_le (y * s); rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)] at this; linarith only [this, hy, b6]
    have ts := adv_tsallis_step (hp i) (hu i) (g0 i) (by positivity) dn
    have eq : y ^ 2 * (p i * s) / (2 * β / 3) = (d0 ^ 2 / pt i0) * (3 / 2) * p i * (s / β) / pt i0 := by dsimp [y]; field_simp [(pt0 i0).ne', b0.ne']
    have d1 : d0 ^ 2 / pt i0 ≤ 8 / 3 := (div_le_iff₀ (pt0 i0)).mpr (by linarith only [d02, pti0])
    have bn : (d0 ^ 2 / pt i0) * (3 / 2) * p i ≤ 2 := by linarith only [mul_le_mul (show (d0 ^ 2 / pt i0) * (3 / 2) ≤ 4 by linarith only [d1]) hpi (p0 i) (by norm_num)]
    exact ts.trans (eq.trans_le (div_le_div_of_nonneg_right ((adv_mr bn (div_nonneg (sqrt_nonneg (p i)) b0.le)).trans_eq (by ring)) (pt0 i0).le))
   rw [← add_sum_erase univ _ (mem_univ i0)]
   have hc : (∑ i ∈ S, 2 * sqrt (p i) / β) + ∑ j ∈ S, (4 / 3) * sqrt (p j) / β = (10 / 3) * (∑ i ∈ S, sqrt (p i)) / β := by
    rw [← sum_add_distrib, mul_sum, sum_div]; exact sum_congr rfl fun i _ => by ring
   have tl := lemma4_zPot_ge_half_tail p0 p1 mx
   linarith only [pi0, hc, sum_le_sum fun j (_ : j ∈ S) => pr j, div_le_div_of_nonneg_right (show (10 / 3) * ∑ i ∈ S, sqrt (p i) ≤ 7 * zPot p by linarith only [tl, z0]) b0.le]
lemma lemma5_adv_stability_case1 {K : ℕ} (hK : 2 ≤ K) {t : ℕ} {st : PolicyState K} (hv : ValidState hK t st) (hcase : epochOf (t + 1) < mStar K hK) {ℓ : Fin K → ℝ} (hℓ : ∀ i, ℓ i ∈ Set.Icc (0 : ℝ) 1) :
 ∑ j : Fin K, activePtilde hK t st j * stabVal (activeBeta t st) (activeGamma hK t st) (activeP hK t st) (estLoss hK t st (j, ℓ j)) ≤ 7 * zPot (activeP hK t st) / activeBeta t st := let _ := hcase; lemma5_adv_stability hK hv hℓ
lemma lemma5_adv_stability_case2 {K : ℕ} (hK : 2 ≤ K) {t : ℕ} {st : PolicyState K} (hv : ValidState hK t st) (hcase : mStar K hK ≤ epochOf (t + 1)) {ℓ : Fin K → ℝ} (hℓ : ∀ i, ℓ i ∈ Set.Icc (0 : ℝ) 1) :
 ∑ j : Fin K, activePtilde hK t st j * stabVal (activeBeta t st) (activeGamma hK t st) (activeP hK t st) (estLoss hK t st (j, ℓ j)) ≤ 7 * zPot (activeP hK t st) / activeBeta t st := let _ := hcase; lemma5_adv_stability hK hv hℓ
lemma sqrt_log_hasDerivAt {x : ℝ} (hx : 1 < x) :
 HasDerivAt (fun y : ℝ => 2 * sqrt (log y)) (1 / (x * sqrt (log x))) x := by
 have x0 : x ≠ 0 := by linarith
 have hl := log_pos hx; have sq := sqrt_pos.mpr hl
 have ds : HasDerivAt sqrt (1 / (2 * sqrt (log x))) (log x) := by
  rw [funext sqrt_eq_rpow]
  convert hasDerivAt_rpow_const (x := log x) (p := (1 / 2 : ℝ)) (Or.inl hl.ne') using 1
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, rpow_neg hl.le]; simp_rw [← sqrt_eq_rpow]; field_simp [sq.ne']
 convert (ds.comp x (by simpa [one_div] using hasDerivAt_log x0)).const_mul (2 : ℝ) using 1
 field_simp [x0, sq.ne']
private lemma adv_mvt_sqrt_log {a : ℝ} (ha : 2 ≤ a) :
 ∃ ξ ∈ Set.Ioo a (a + 1), 2 * sqrt (log (a + 1)) - 2 * sqrt (log a) = 1 / (ξ * sqrt (log ξ)) := by
 obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope (a := a) (b := a + 1) (fun y => 2 * sqrt (log y)) (fun y => 1 / (y * sqrt (log y))) (by linarith) (fun y hy => (sqrt_log_hasDerivAt (by linarith [hy.1])).continuousAt.continuousWithinAt) (fun y hy => sqrt_log_hasDerivAt (by linarith [hy.1]))
 exact ⟨ξ, hξ, by rw [hs]; ring⟩
private lemma adv_mvt_mono {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) : 1 / (y * sqrt (log y)) ≤ 1 / (x * sqrt (log x)) :=
 one_div_le_one_div_of_le (mul_pos (by linarith) (sqrt_pos.mpr (log_pos hx))) (mul_le_mul hxy (sqrt_le_sqrt (log_le_log (by linarith) hxy)) (sqrt_nonneg _) (by linarith))
lemma inv_mul_sqrt_log_le_diff {a : ℝ} (ha : 2 ≤ a) : 1 / ((a + 1) * sqrt (log (a + 1))) ≤ 2 * sqrt (log (a + 1)) - 2 * sqrt (log a) := by
 obtain ⟨ξ, hξ, eq⟩ := adv_mvt_sqrt_log ha; rw [eq]; exact adv_mvt_mono (by linarith [hξ.1]) hξ.2.le
lemma diff_le_inv_mul_sqrt_log {a : ℝ} (ha : 2 ≤ a) : 2 * sqrt (log (a + 1)) - 2 * sqrt (log a) ≤ 1 / (a * sqrt (log a)) := by
 obtain ⟨ξ, hξ, eq⟩ := adv_mvt_sqrt_log ha; rw [eq]; exact adv_mvt_mono (by linarith) hξ.1.le
private lemma adv_sum_Ico_sub (f : ℕ → ℝ) {a m : ℕ} (h : a ≤ m) : ∑ t ∈ Ico a m, (f (t + 1) - f t) = f m - f a := by
 induction m, h using Nat.le_induction with | base => simp | succ k hk ih => rw [sum_Ico_succ_top hk, ih]; ring
lemma lemma6_eps_sum_upper (N : ℕ) : ∑ t ∈ range N, epsSeq (t + 1) ≤ 1 + 2 * sqrt (log ((N : ℝ) + 1)) := by
 by_cases hN : N ≤ 2
 · have : (N : ℝ) ≤ 2 := by exact_mod_cast hN
   linarith [show ∑ t ∈ range N, epsSeq (t + 1) ≤ (N : ℝ) * (1 / 4) by simpa using sum_le_sum (s := range N) fun t _ => epsSeq_le_quarter (t + 1), sqrt_nonneg (log ((N : ℝ) + 1))]
 · push_neg at hN
   have sp : ∑ t ∈ range N, epsSeq (t + 1) = epsSeq 1 + epsSeq 2 + ∑ t ∈ Ico 2 N, epsSeq (t + 1) := by rw [← sum_range_add_sum_Ico _ (by omega : 2 ≤ N), sum_range_succ, sum_range_one]
   have ht : ∑ t ∈ Ico 2 N, epsSeq (t + 1) ≤ 2 * sqrt (log (N : ℝ)) - 2 * sqrt (log 2) := (sum_le_sum fun t ht => by
     have t2 : (2 : ℝ) ≤ t := by exact_mod_cast (mem_Ico.mp ht).1
     have h1 : epsSeq (t + 1) ≤ 1 / (((t + 1 : ℕ) : ℝ) * sqrt (log (((t + 1 : ℕ) : ℝ) + 10))) := min_le_right _ _
     push_cast at h1 ⊢
     exact h1.trans ((one_div_le_one_div_of_le (mul_pos (by linarith) (sqrt_pos.mpr (log_pos (by linarith)))) (adv_ml (sqrt_le_sqrt (log_le_log (by linarith) (by linarith))) (by linarith))).trans (inv_mul_sqrt_log_le_diff t2))).trans_eq (by simpa using adv_sum_Ico_sub (fun m => 2 * sqrt (log (m : ℝ))) (by omega : 2 ≤ N))
   linarith [sp, epsSeq_le_quarter 1, epsSeq_le_quarter 2, sqrt_nonneg (log 2), sqrt_le_sqrt (log_le_log (Nat.cast_pos.mpr (by omega)) (by linarith : (N : ℝ) ≤ N + 1))]
lemma lemma6_eps_sum_lower (N : ℕ) (hN : 256 ≤ N) : (1 / 2) * sqrt (log (N : ℝ)) ≤ ∑ t ∈ range N, epsSeq (t + 1) := by
 set s2 := sqrt 2; set L := log (N : ℝ); let g (m : ℕ) := 2 * sqrt (log ((m : ℝ) + 1))
 have dr := sum_le_sum_of_subset_of_nonneg (show Ico 9 N ⊆ range N from fun x hx => mem_range.mpr (mem_Ico.mp hx).2) (fun t _ _ => epsSeq_nonneg (r := t + 1) (by omega))
 have tm : ∀ t ∈ Ico 9 N, (1 / s2) * (g (t + 1) - g t) ≤ epsSeq (t + 1) := fun t ht => by
  set r := t + 1; set lr := log (r : ℝ); set lr10 := log ((r : ℝ) + 10)
  have hr : (10 : ℝ) ≤ r := by exact_mod_cast (show 10 ≤ r by have := (mem_Ico.mp ht).1; omega)
  have l1 : 1 ≤ lr10 := by linarith [log_le_log (exp_pos 1) (by linarith [exp_one_bounds.2] : exp 1 ≤ (r : ℝ) + 10), log_exp 1]
  have eq : epsSeq r = 1 / ((r : ℝ) * sqrt lr10) := min_eq_right (by have : 1 ≤ sqrt lr10 := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith); rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have s2r : sqrt lr10 ≤ s2 * sqrt lr := by rw [← sqrt_mul (by norm_num)]; exact sqrt_le_sqrt (by have h1 := log_le_log (by linarith) (show (r : ℝ) + 10 ≤ (r : ℝ) ^ 2 by nlinarith); rw [log_pow] at h1; simpa [lr, lr10] using h1)
  have hdg : g (t + 1) - g t ≤ 1 / ((r : ℝ) * sqrt lr) := by simpa [g, r, lr, Nat.cast_add] using diff_le_inv_mul_sqrt_log (a := (r : ℝ)) (by linarith)
  exact (adv_ml hdg (by positivity)).trans (by rw [eq, one_div_mul_one_div]; exact one_div_le_one_div_of_le (mul_pos (by linarith) (sqrt_pos.mpr (by linarith))) (by nlinarith))
 have h1 := (sum_le_sum tm).trans_eq' (by rw [← mul_sum, adv_sum_Ico_sub g (by omega : 9 ≤ N)]); dsimp only [g] at h1; norm_num at h1
 have h2 : s2⁻¹ * (2 * sqrt (log ((N : ℝ) + 1)) - 2 * sqrt (log 10)) = s2 * (sqrt (log ((N : ℝ) + 1)) - sqrt (log 10)) := by dsimp [s2]; field_simp [(sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; rw [sq_sqrt (by norm_num)]
 have hl : (5.544 : ℝ) < L := (show (5.544 : ℝ) < log 256 by rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, log_pow]; push_cast; linarith [log_two_gt]).trans_le (log_le_log (by norm_num) (by exact_mod_cast hN))
 have r10 : sqrt (log 10) ≤ 0.645 * sqrt L := by have := sqrt_le_sqrt (show log 10 ≤ 0.645 ^ 2 * L by linarith [log_ten_lt]); rwa [sqrt_mul (by norm_num), sqrt_sq (by norm_num)] at this
 nlinarith [sqrt_le_sqrt (log_le_log (Nat.cast_pos.mpr (by omega)) (by linarith : (N : ℝ) ≤ N + 1)), (lt_sqrt (by norm_num)).mpr (by norm_num : (1.414 : ℝ) ^ 2 < 2), sqrt_nonneg L, sqrt_nonneg (2 : ℝ)]
def compQ {K : ℕ} (T : ℕ) (iStar : Fin K) : Fin K → ℝ := fun i => (if i = iStar then 1 - 1 / (T : ℝ) else 0) + 1 / ((K : ℝ) * (T : ℝ))
lemma compQ_pos {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T) (iStar i : Fin K) : 0 < compQ T iStar i := by
 unfold compQ; have t0 : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega); have := div_le_one_of_le₀ (Nat.one_le_cast.mpr hT) t0.le; have := div_pos one_pos (mul_pos (adv_k0 hK) t0); split_ifs <;> linarith
lemma compQ_sum_one {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T) (iStar : Fin K) : ∑ i : Fin K, compQ T iStar i = 1 := by
 unfold compQ; have t0 : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < T)).ne'
 rw [sum_add_distrib]; simp only [sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [(adv_k0 hK).ne', t0]; ring
lemma compQ_loss_excess {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T) (iStar : Fin K) {ℓ : Fin K → ℝ} (hℓ : ∀ i, ℓ i ∈ Set.Icc (0 : ℝ) 1) :
 ∑ i : Fin K, ℓ i * compQ T iStar i ≤ ℓ iStar + 1 / (T : ℝ) := by
 have t0 : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
 have h1 : ∀ i, ℓ i * compQ T iStar i = (if i = iStar then ℓ i * (1 - 1 / (T : ℝ)) else 0) + (1 / ((K : ℝ) * T)) * ℓ i := fun i => by unfold compQ; split_ifs <;> ring
 simp only [h1, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ↓reduceIte]
 have h2 : (1 / ((K : ℝ) * T)) * ∑ i, ℓ i ≤ 1 / (T : ℝ) := (adv_ml (sum_le_sum fun i _ => (hℓ i).2) (by positivity)).trans_eq (by simp; field_simp [(adv_k0 hK).ne', t0.ne'])
 linarith [div_nonneg (hℓ iStar).1 t0.le, show ℓ iStar * (1 - 1 / (T : ℝ)) = ℓ iStar - ℓ iStar / T by ring]
lemma neg_log_one_sub_inv_le {T : ℕ} (hT : 2 ≤ T) : -log (1 - 1 / (T : ℝ)) ≤ 2 / (T : ℝ) := by
 have t2 : (2 : ℝ) ≤ T := Nat.ofNat_le_cast.mpr hT; have hp : 0 < 1 - 1 / (T : ℝ) := by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) t2]
 have hl := log_le_sub_one_of_pos (inv_pos.mpr hp); rw [log_inv] at hl; suffices (1 - 1 / (T : ℝ))⁻¹ - 1 ≤ 2 / T by linarith
 rw [show (1 - 1 / (T : ℝ))⁻¹ - 1 = 1 / ((T : ℝ) - 1) by field_simp [(by linarith : (T : ℝ) ≠ 0), (by linarith : (T : ℝ) - 1 ≠ 0)]; ring, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
lemma psiLB_compQ_adv_bound {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T)
 (hist : Fin T → Fin K × ℝ) (iStar : Fin K) :
 let st := runState hK (T - 1) (fun s => hist ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.sub_le T 1)⟩)
 psiLB (activeGamma hK (T - 1) st) (compQ T iStar) ≤ (3 / 2) * sqrt ((K : ℝ) * (T : ℝ)) := by
 intro st; set γ := activeGamma hK (T - 1) st; set m := epochOf T; set q := compQ T iStar
 have hg := activeGamma_valid hK (runState_valid hK (T - 1) (fun s => hist ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.sub_le T 1)⟩))
 rw [Nat.sub_add_cancel hT] at hg
 by_cases hlt : m < mStar K hK
 · have h0 : ∀ i, γ i = 0 := hg.2.1 hlt; unfold psiLB; simp [h0]; positivity
 · push_neg at hlt; set c := cCap K hK m; set L := log ((Tepoch m : ℝ) + 2); set S := univ.erase iStar; set a := Tepoch (m - 1)
   have hm6 : 6 ≤ m := (mStar_ge_six hK).trans hlt; have hTp := Tepoch_pred_lt_of_pos hT; have k2 : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK; have t1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT; have k0 := adv_k0 hK; have t0 : (0 : ℝ) < T := by linarith
   have t256 : 256 * (K : ℝ) < T := by linarith [Tepoch_mStar_pred_gt hK, (Nat.cast_le (α := ℝ)).mpr (Tepoch_mono (by omega : mStar K hK - 1 ≤ m - 1)), (Nat.cast_lt (α := ℝ)).mpr hTp]
   have hT2 : 2 ≤ T := by exact_mod_cast (show (2 : ℝ) ≤ T by linarith)
   have γc : ∀ i, γ i ≤ c := hg.2.2.2.2; have c0 : 0 ≤ c := cCap_nonneg hK m; have L2 : (0.693 : ℝ) < L := log_two_gt.trans_le (log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (Tepoch m)]))
   unfold psiLB; rw [← add_sum_erase univ _ (mem_univ iStar), neg_add]
   refine (add_le_add (b := 2 * c / T) (d := (K : ℝ) * c * (2 * L)) ?_ ?_).trans ?_
   · have q1 : q iStar ≤ 1 := (single_le_sum (fun j _ => (compQ_pos hK hT iStar j).le) (mem_univ _)).trans_eq (compQ_sum_one hK hT iStar)
     have qg : 1 - 1 / (T : ℝ) ≤ q iStar := by unfold q compQ; simp only [↓reduceIte]; linarith [show 0 ≤ 1 / ((K : ℝ) * T) by positivity]
     have m1 : 0 < 1 - 1 / (T : ℝ) := by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ T)]
     have h1 := mul_le_mul (γc iStar) ((neg_le_neg (log_le_log m1 qg)).trans (neg_log_one_sub_inv_le hT2)) (by linarith [log_nonpos (compQ_pos hK hT iStar iStar).le q1]) c0
     linarith [show -(γ iStar * log (q iStar)) = γ iStar * -log (q iStar) by ring, show c * (2 / (T : ℝ)) = 2 * c / T by ring]
   · have lKT : log ((K : ℝ) * T) ≤ 2 * L := by have : (T : ℝ) ≤ Tepoch m := Nat.cast_le.mpr (le_Tepoch_epochOf T); have h1 := log_le_log (mul_pos k0 t0) (show (K : ℝ) * T ≤ ((Tepoch m : ℝ) + 2) ^ 2 by nlinarith); rw [log_pow] at h1; simpa [L] using h1
     rw [← sum_neg_distrib, sum_congr rfl fun i hi => show -(γ i * log (q i)) = γ i * log ((K : ℝ) * T) by rw [show q i = ((K : ℝ) * T)⁻¹ by unfold q compQ; simp [(mem_erase.mp hi).1], log_inv]; ring]
     exact ((sum_le_sum fun i _ => mul_le_mul (γc i) lKT (log_nonneg (by nlinarith)) c0).trans_eq (by rw [sum_const, nsmul_eq_mul])).trans ((adv_mr (by exact_mod_cast (card_le_card (erase_subset iStar univ)).trans_eq (by simp) : (S.card : ℝ) ≤ K) (by positivity)).trans_eq (by ring))
   · have hh : c ≤ sqrt a / (4 * sqrt K * L) := (cCap_le_hCap hK m).trans_eq (by unfold hCap; rw [if_neg (by omega)])
     have aT : sqrt a ≤ sqrt (T : ℝ) := sqrt_le_sqrt (Nat.cast_le.mpr hTp.le)
     have h1 : (K : ℝ) * (sqrt a / (4 * sqrt K * L)) * (2 * L) = (1 / 2) * (sqrt K * sqrt a) := by field_simp [(sqrt_pos.mpr k0).ne', (by linarith : L ≠ 0)]; rw [sq_sqrt k0.le]; ring
     have h2 : (K : ℝ) * c * (2 * L) ≤ (1 / 2) * (sqrt K * sqrt a) := by rw [← h1]; nlinarith only [hh, show 0 ≤ (K : ℝ) * (2 * L) by positivity]
     have Kcl : (K : ℝ) * c * (2 * L) ≤ (1 / 2) * sqrt ((K : ℝ) * T) := by rw [sqrt_mul k0.le]; nlinarith only [h2, aT, sqrt_nonneg (K : ℝ)]
     have KL : 2 ≤ (K : ℝ) * (2 * L) := by nlinarith only [k2, L2]
     linarith only [Kcl, (div_le_self (by linarith only [c0]) t1).trans (show 2 * c ≤ (K : ℝ) * c * (2 * L) by nlinarith only [KL, c0]), sqrt_nonneg ((K : ℝ) * T)]
private lemma adv_zPot_le {K t : ℕ} (hK : 2 ≤ K) (hist : Fin t → Fin K × ℝ) :
 zPot (activeP hK t (runState hK t hist)) ≤ sqrt K := by
 have hv := runState_valid hK t hist; have b := adv_β0 hv; have g := (activeGamma_valid hK hv).2.2.2.1
 exact zPot_le_sqrt_K (ftrlDist_nonneg hK _ b g) (ftrlDist_sum_one hK _ b g)
private lemma adv_U_le {K T : ℕ} (hK : 2 ≤ K) (hist : Fin T → Fin K × ℝ) :
 ∀ n (hn : n ≤ T), (runState hK n fun s => hist ⟨s.1, lt_of_lt_of_le s.2 hn⟩).U ≤ 36 + n := by
 intro n hn; induction n with
 | zero => simp [runState, initState]
 | succ n ih =>
   let f : Fin n → Fin K × ℝ := fun s => hist ⟨s.1, lt_of_lt_of_le s.2 (Nat.le_of_succ_le hn)⟩
   have := (div_le_one (sqrt_pos.mpr (adv_k0 hK))).mpr (adv_zPot_le hK f)
   have hst : (runState hK (n + 1) fun s => hist ⟨s.1, lt_of_lt_of_le s.2 hn⟩).U = (runState hK n f).U + zPot (activeP hK n (runState hK n f)) / sqrt K := rfl
   rw [hst]; push_cast; linarith [ih (Nat.le_of_succ_le hn)]
private lemma adv_sqrt_U_sub {K T : ℕ} (hK : 2 ≤ K) (hist : Fin T → Fin K × ℝ) {n : ℕ} (hn : n ≤ T) :
 sqrt (runState hK n fun s => hist ⟨s.1, lt_of_lt_of_le s.2 hn⟩).U - 6 ≤ sqrt (T : ℝ) := by
 have : (n : ℝ) ≤ T := by exact_mod_cast hn
 have h1 := sqrt_le_sqrt (show (runState hK n fun s => hist ⟨s.1, lt_of_lt_of_le s.2 hn⟩).U ≤ 36 + T by linarith [adv_U_le hK hist n hn])
 have h2 : sqrt (36 + (T : ℝ)) ≤ 6 + sqrt (T : ℝ) := (sqrt_le_left (by positivity)).mpr (by nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) T), sqrt_nonneg (T : ℝ)])
 linarith
lemma penTs_adv_bound {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T) (hist : Fin T → Fin K × ℝ) :
 penTs hK hist ≤ 16 * sqrt ((K : ℝ) * (T : ℝ)) := by
 let st (t : ℕ) (ht : t ≤ T) := runState hK t fun s => hist ⟨s.1, lt_of_lt_of_le s.2 ht⟩
 let g (t : ℕ) := if ht : t < T then sqrt (st t ht.le).U + bSeq (t + 1) else 0
 have h0 : 2 * activeBeta 0 (st 0 (Nat.zero_le T)) * zPot (activeP hK 0 (st 0 (Nat.zero_le T))) ≤ 12 * sqrt K := by rw [activeBeta_zero]; linarith [adv_zPot_le hK fun s : Fin 0 => hist ⟨s.1, lt_of_lt_of_le s.2 (Nat.zero_le T)⟩]
 have gT : g (T - 1) = sqrt (st (T - 1) (Nat.sub_le T 1)).U + bSeq T := by simp only [g, dif_pos (show T - 1 < T by omega), Nat.sub_add_cancel hT]
 have g0 : g 0 = 6 + bSeq 1 := by simp only [g, dif_pos (show 0 < T by omega), st, runState, initState]; rw [show (36 : ℝ) = 6 ^ 2 by norm_num, sqrt_sq (by norm_num)]
 have hbT : bSeq T ≤ sqrt (T : ℝ) := div_le_self (sqrt_nonneg _) (log_log_add100_gt_one (by exact_mod_cast hT)).le
 have hb : bSeq T - bSeq 1 ≤ sqrt (T : ℝ) := by linarith [bSeq_pos (r := 1) le_rfl]
 have sT : 1 ≤ sqrt (T : ℝ) := by rw [le_sqrt (by norm_num) (Nat.cast_nonneg T)]; norm_num; exact_mod_cast hT
 unfold penTs
 calc 2 * activeBeta 0 _ * zPot _ + 2 * ∑ t ∈ range (T - 1), _
   ≤ 12 * sqrt K + 2 * ∑ t ∈ range (T - 1), sqrt K * (g (t + 1) - g t) := add_le_add h0 <| adv_ml (sum_le_sum fun t hm => by
      have t1 : t + 1 < T := by have := mem_range.mp hm; omega
      have ht0 := Nat.lt_of_succ_lt t1; rw [dif_pos t1]; let f : Fin (t + 1) → Fin K × ℝ := fun s => hist ⟨s.1, lt_of_lt_of_le s.2 t1.le⟩
      set u1 := sqrt (st (t + 1) t1.le).U; set u0 := sqrt (st t ht0.le).U
      have d0 := sub_nonneg.mpr (activeBeta_mono_step hK t f); have Um : u0 ≤ u1 := sqrt_le_sqrt (runState_U_mono hK t f); have bm : bSeq (t + 1) ≤ bSeq (t + 2) := bSeq_mono (by omega) (by omega)
      have dl : activeBeta (t + 1) (st (t + 1) t1.le) - activeBeta t (st t ht0.le) ≤ g (t + 1) - g t := by
       simp only [g, dif_pos t1, dif_pos ht0, activeBeta]; rcases le_total u1 (bSeq (t + 2)) with h | h
       · rw [max_eq_right h]; linarith [le_max_right u0 (bSeq (t + 1))]
       · rw [max_eq_left h]; linarith [le_max_left u0 (bSeq (t + 1))]
      exact (adv_ml (adv_zPot_le hK _) d0).trans ((adv_mr dl (sqrt_nonneg _)).trans_eq (mul_comm _ _))) (by norm_num)
 _ = 12 * sqrt K + 2 * (sqrt K * (g (T - 1) - g 0)) := by rw [← mul_sum, sum_range_sub g (T - 1)]
 _ ≤ 16 * sqrt ((K : ℝ) * T) := by rw [gT, g0, sqrt_mul (adv_k0 hK).le]; nlinarith [adv_sqrt_U_sub hK hist (Nat.sub_le T 1), sqrt_nonneg (K : ℝ)]
lemma stab_sum_adv_bound {K T : ℕ} (hK : 2 ≤ K) (hist : Fin T → Fin K × ℝ) :
 let st : (t : ℕ) → t ≤ T → PolicyState K := fun t ht => runState hK t (fun s => hist ⟨s.1, Nat.lt_of_lt_of_le s.2 ht⟩)
 ∑ t : Fin T, 7 * zPot (activeP hK t.1 (st t.1 t.2.le)) / activeBeta t.1 (st t.1 t.2.le) ≤
  15 * sqrt ((K : ℝ) * (T : ℝ)) := by
 intro st; have sK := sqrt_pos.mpr (adv_k0 hK); set k := sqrt (37 / 36)
 let U (t : ℕ) := if h : t ≤ T then (st t h).U else (st T le_rfl).U
 have df : sqrt (U T) - sqrt (U 0) ≤ sqrt (T : ℝ) := by
  have U0 : sqrt (U 0) = 6 := by simp only [U, dif_pos (Nat.zero_le T), st, runState, initState]; rw [show (36 : ℝ) = 6 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [U0, show U T = (st T le_rfl).U by simp [U]]; exact adv_sqrt_U_sub hK hist le_rfl
 have c14 : 14 * k ≤ 15 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 37 / 36), sqrt_nonneg (37 / 36 : ℝ)]
 refine ((sum_le_sum fun t _ => show _ ≤ 14 * k * sqrt K * (sqrt (U (t.1 + 1)) - sqrt (U t.1)) from ?_).trans_eq
  (by rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun t => sqrt (U (t + 1)) - sqrt (U t)), sum_range_sub (fun t => sqrt (U t)) T])).trans ?_
 · set z := zPot (activeP hK t.1 (st t.1 t.2.le)); set b := activeBeta t.1 (st t.1 t.2.le); set a := U t.1; set c := U (t.1 + 1); let f : Fin t.1 → Fin K × ℝ := fun s => hist ⟨s.1, lt_of_lt_of_le s.2 t.2.le⟩
   have hv := runState_valid hK t.1 f; have b0 := adv_β0 hv; have g := (activeGamma_valid hK hv).2.2.2.1; have z0 : 0 ≤ z := zPot_nonneg (ftrlDist_nonneg hK _ b0 g) (ftrlDist_sum_one hK _ b0 g)
   have ha : a = (st t.1 t.2.le).U := by simp [a, U, t.2.le]
   have hc : c = (st t.1 t.2.le).U + z / sqrt K := by simp only [c, U, dif_pos (Nat.succ_le_of_lt t.2)]; rfl
   have a36 : 36 ≤ a := by rw [ha]; exact hv.U_ge
   have d0 : 0 ≤ c - a := by linarith [div_nonneg z0 sK.le]
   have d1 : c - a ≤ 1 := by linarith [(div_le_one sK).mpr (adv_zPot_le hK f)]
   have inv : 1 / sqrt a ≤ k / sqrt c := by rw [div_le_div_iff₀ (sqrt_pos.mpr (by linarith)) (sqrt_pos.mpr (by linarith)), one_mul, ← sqrt_mul (by norm_num)]; exact sqrt_le_sqrt (by linarith)
   have alg : (c - a) / sqrt c ≤ 2 * (sqrt c - sqrt a) := (div_le_iff₀ (sqrt_pos.mpr (by linarith))).mpr (by nlinarith [mul_self_sqrt (by linarith : 0 ≤ c), mul_self_sqrt (by linarith : 0 ≤ a), sqrt_le_sqrt (by linarith : a ≤ c)])
   have ze : z = sqrt K * (c - a) := by rw [hc, ha]; field_simp [sK.ne']; ring
   have h1 : 7 * z / b ≤ 7 * sqrt K * (c - a) * (1 / sqrt a) := (div_le_div_of_nonneg_left (by linarith) (sqrt_pos.mpr (by linarith : 0 < a)) (by rw [ha]; exact le_max_left _ _)).trans_eq (by rw [ze]; ring)
   nlinarith [show 0 ≤ 7 * sqrt K * (c - a) by positivity, show 0 ≤ 7 * k * sqrt K by positivity, show 7 * sqrt K * (c - a) * (k / sqrt c) = 7 * k * sqrt K * ((c - a) / sqrt c) by ring]
 · rw [sqrt_mul (adv_k0 hK).le]
   exact (adv_ml df (by positivity)).trans (by nlinarith [show 0 ≤ sqrt K * sqrt (T : ℝ) by positivity])
theorem detArmRegret_policyPi_le {K T : ℕ} (hK : 2 ≤ K) (hT : 1 ≤ T) (adv : DetAdversary K) (iStar : Fin K) :
 detArmRegret (policyPi K hK) adv T iStar ≤ 50 * sqrt ((K : ℝ) * (T : ℝ)) := by
 let P := policyPi K hK; let q := compQ T iStar; set rt := sqrt ((K : ℝ) * T); let H {n : ℕ} (v : Fin n → Fin K) := obsHistory adv v
 let s (t : ℕ) (v : Fin t → Fin K) := runState hK t (H v); let p (t : ℕ) v := activeP hK t (s t v); let β (t : ℕ) v := activeBeta t (s t v)
 let γ (t : ℕ) v := activeGamma hK t (s t v); let e (t : ℕ) v j := estLoss hK t (s t v) (j, adv.loss t v j); let r (t : Fin T) (a : Fin T → Fin K) := prefixActs a t.2.le
 let F (a : Fin T → Fin K) := ∑ t : Fin T, ∑ i : Fin K, e t.1 (r t a) (a t) i * (p t.1 (r t a) i - q i)
 let G (t : Fin T) (a : Fin T → Fin K) := stabVal (β t.1 (r t a)) (γ t.1 (r t a)) (p t.1 (r t a)) (e t.1 (r t a) (a t))
 have reg : detArmRegret P adv T iStar ≤ (∑ t ∈ range T, epsSeq (t + 1)) + 1 + detExpect P adv T F := by
  rw [detArmRegret_eq_prob_sum, detExpect_sum, ← Fin.sum_univ_eq_sum_range (fun t => epsSeq (t + 1)), show (1 : ℝ) = ∑ _t : Fin T, (1 / (T : ℝ)) by simp [(Nat.cast_pos.mpr (by omega : 0 < T) : (0 : ℝ) < T).ne'], ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [detExpect_round P adv t (fun v j => ∑ i, e t.1 v j i * (p t.1 v i - q i)), ← detExpect_const P adv t.1 (epsSeq (t.1 + 1) + 1 / (T : ℝ)), ← detExpect_add]
  refine detExpect_mono P adv t.1 fun v => ?_
  set ℓ := adv.loss t.1 v; have hv := runState_valid hK t.1 (H v)
  have hu : ∑ j, P.prob t.1 (H v) j * ∑ i, e t.1 v j i * (p t.1 v i - q i) = ∑ i, ℓ i * (p t.1 v i - q i) := by
   simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun i _ => ?_; rw [← estLoss_unbiased hK hv ℓ i, sum_mul]; exact sum_congr rfl fun j _ => by dsimp [P, policyPi]; ring
  have p0 : ∀ i, 0 ≤ p t.1 v i := ftrlDist_nonneg hK _ (adv_β0 hv) (activeGamma_valid hK hv).2.2.2.1
  have ps : ∑ i, P.prob t.1 (H v) i * (ℓ i - ℓ iStar) = (∑ i, activePtilde hK t.1 (s t.1 v) i * ℓ i) - ℓ iStar := by simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, P.prob_sum_one, one_mul]; rfl
  have sb : ∑ i, ℓ i * (p t.1 v i - q i) = (∑ i, p t.1 v i * ℓ i) - ∑ i, ℓ i * q i := by rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [hu, ps, sb]; dsimp [activePtilde]; linarith [mixDist_loss_excess hK p0 (adv.loss_mem t.1 v) (epsSeq_nonneg (r := t.1 + 1) (by omega)), compQ_loss_excess hK hT iStar (adv.loss_mem t.1 v)]
 have ftrl : detExpect P adv T F ≤ (35 / 2) * rt + ∑ t : Fin T, detExpect P adv T (G t) := by
  rw [← detExpect_sum, ← detExpect_const P adv T ((35 / 2) * rt), ← detExpect_add]; refine detExpect_mono P adv T fun a => ?_
  let sT := runState hK (T - 1) fun u => H a ⟨u.1, Nat.lt_of_lt_of_le u.2 (Nat.sub_le T 1)⟩
  have h2 : F a ≤ psiLB (activeGamma hK (T - 1) sT) q + penTs hK (H a) + ∑ t, G t a := lemma2_ftrl_pathwise hK hT (H a) (compQ_pos hK hT iStar) (compQ_sum_one hK hT iStar)
  linarith [penTs_adv_bound hK hT (H a), (psiLB_compQ_adv_bound hK hT (H a) iStar : psiLB (activeGamma hK (T - 1) sT) q ≤ (3 / 2) * rt)]
 have stb : ∑ t : Fin T, detExpect P adv T (G t) ≤ 15 * rt := by
  refine ((sum_le_sum fun t _ => ?_).trans_eq (detExpect_sum _ _ _ _ _).symm).trans (detExpect_le_const P adv T fun a => stab_sum_adv_bound hK (H a))
  change detExpect P adv T (G t) ≤ detExpect P adv T fun a => 7 * zPot (p t.1 (r t a)) / β t.1 (r t a)
  rw [detExpect_round P adv t (fun v j => stabVal (β t.1 v) (γ t.1 v) (p t.1 v) (e t.1 v j)), detExpect_prefix P adv t.2.le (fun v => 7 * zPot (p t.1 v) / β t.1 v)]
  exact detExpect_mono P adv t.1 fun v => lemma5_adv_stability hK (runState_valid hK t.1 (H v)) (adv.loss_mem t.1 v)
 have eps : (∑ t ∈ range T, epsSeq (t + 1)) + 1 ≤ 4 * rt := by linarith [lemma6_eps_sum_upper T, sqrt_le_sqrt (show log ((T : ℝ) + 1) ≤ T by linarith [log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (T : ℝ) + 1)]), (le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast (show 1 ≤ K * T by nlinarith) : (1 : ℝ) ^ 2 ≤ (K : ℝ) * T), sqrt_le_sqrt (by exact_mod_cast Nat.le_mul_of_pos_left T (by omega : 0 < K) : (T : ℝ) ≤ (K : ℝ) * T)]
 linarith [sqrt_nonneg ((K : ℝ) * T)]
theorem theorem1_adversarial_any {K : ℕ} (hK : 2 ≤ K) {Ω : Type*} [MeasurableSpace Ω] (R : RandAdversary K Ω) (T : ℕ) (hT : 1 ≤ T) :
 advPseudoRegret hK (policyPi K hK) R T ≤ 50 * sqrt ((K : ℝ) * (T : ℝ)) :=
 advPseudoRegret_le_of_det hK (policyPi K hK) R T (50 * sqrt ((K : ℝ) * (T : ℝ))) (fun adv iStar => detArmRegret_policyPi_le hK hT adv iStar)
end
section
private def sa_l (n : ℕ) : ℝ := log (log ((n : ℝ) + 100))
private lemma sa_l1 {n : ℕ} (hn : 1 ≤ n) : 1 < sa_l n := log_log_add100_gt_one (by exact_mod_cast hn)
private lemma sa_lm {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : sa_l a ≤ sa_l b := by
 have:(1:ℝ)<=a:=(by exact_mod_cast ha);have:(a:ℝ)<=b:=(by exact_mod_cast hab)
 exact log_le_log (by linarith [log_101_gt_four,log_le_log (by norm_num:(0:ℝ)<101) (by linarith:(101:ℝ)<=a+100)]) (log_le_log (by linarith) (by linarith))
private abbrev sa_ml:=@mul_le_mul_of_nonneg_left
private abbrev sa_ss:=@Finset.sum_le_sum_of_subset_of_nonneg
lemma log_log_1100_lt_three : log (log 1100) < 3 := by
 have h (a:ℝ) (n:ℕ) (ha:a<(2.69:ℝ)^(n+1)):a<exp ((n+1:ℕ):ℝ):=by
  rw [show exp ((n+1:ℕ):ℝ)=exp 1^(n+1) by rw [<- exp_nat_mul];simp];exact ha.trans (pow_lt_pow_left₀ exp_one_bounds.1 (by norm_num) n.succ_ne_zero)
 have h1:log 1100<8:=(by simpa [log_exp] using log_lt_log (by norm_num) (h 1100 7 (by norm_num)))
 have h2:(8:ℝ)<exp 3:=(by simpa using h 8 2 (by norm_num))
 simpa [log_exp] using log_lt_log (log_pos (by norm_num)) (h1.trans h2)
lemma bSeq_1000_sq_gt_72 : (72 : ℝ) < (bSeq 1000) ^ 2 := by
 unfold bSeq bSeqFun;rw [div_pow,sq_sqrt (by norm_num)]
 have h1:0<sa_l 1000:=(by linarith [sa_l1 (n:=1000) (by omega)])
 have h2:sa_l 1000<3:=(by unfold sa_l;norm_num;exact log_log_1100_lt_three)
 push_cast;change (72:ℝ)<1000/sa_l 1000^2;rw [lt_div_iff₀ (sq_pos_of_pos h1)];nlinarith
lemma amgm_weighted {a b c : ℝ} (hc : 0 < c) : a * b ≤ c * a ^ 2 + b ^ 2 / (4 * c) := by
 have h0:0<=(2*c*a-b)^2/(4*c):=(by positivity)
 have he:c*a^2+b^2/(4*c)-a*b=(2*c*a-b)^2/(4*c):=(by field_simp [hc.ne'];ring)
 linarith only [h0,he]
def invLogLogSum (T : ℕ) : ℝ :=
 ∑ t ∈ range (T - 1), 1 / (((t + 1 : ℕ) : ℝ) * (log (log (((t + 1 : ℕ) : ℝ) + 100))) ^ 2)
def pathIntRegret {K T : ℕ} (hK : 2 ≤ K) (Δ : Fin K → ℝ) (iStar : Fin K) (hist : Fin T → Fin K × ℝ) : ℝ :=
 ∑ t : Fin T, ∑ i ∈ univ.erase iStar, Δ i * activeP hK t.1 (runState hK t.1 (fun s => hist ⟨s.1, Nat.lt_of_lt_of_le s.2 t.2.le⟩)) i
theorem lemma7_penTs_pathwise {K T : ℕ} (hK : 2 ≤ K) (hT : 2 ≤ T) (hist : Fin T → Fin K × ℝ) (iStar : Fin K)
 (Δ : Fin K → ℝ) (hΔ_pos : ∀ i ∈ univ.erase iStar, 0 < Δ i) {Δmin η : ℝ} (hΔmin_pos : 0 < Δmin)
 (hΔmin_le : ∀ i ∈ univ.erase iStar, Δmin ≤ Δ i) (hη : 0 < η) :
 penTs hK hist ≤ η * pathIntRegret hK Δ iStar hist + (77 * sqrt K +
  (invLogLogSum T / (2 * η)) * (∑ i ∈ univ.erase iStar, 1 / Δ i) + 8 * (K : ℝ) * (log (log ((T : ℝ) + 100))) ^ 2 / (η * Δmin)) := by
 let st (t:ℕ) (ht:t<=T):=runState hK t fun s=>hist ⟨s.1,s.2.trans_le ht⟩
 let p t ht:=activeP hK t (st t ht);let b t ht:=activeBeta t (st t ht)
 let E:=univ.erase iStar;let rg:=range (T-1);let PR:=pathIntRegret hK Δ iStar hist
 let d t:=if ht:t+1<T then (b (t+1) ht.le-b t (Nat.lt_of_succ_lt ht).le)*zPot (p (t+1) ht.le) else 0
 let B t:=if ht:t+1<T then sqrt (st (t+1) ht.le).U<=bSeq (t+2) else True
 have hp (t:ℕ) (ht:t<=T):(∀ i,0<=p t ht i)∧∑ i,p t ht i=1:=by
  have hv:=runState_valid hK t fun s=>hist ⟨s.1,s.2.trans_le ht⟩
  have hb:0<b t ht:=lt_of_lt_of_le (by norm_num) (activeBeta_ge_six hv.U_ge)
  exact ⟨ftrlDist_nonneg hK _ hb (activeGamma_valid hK hv).2.2.2.1,ftrlDist_sum_one hK _ hb (activeGamma_valid hK hv).2.2.2.1⟩
 have h0:2*b 0 T.zero_le*zPot (p 0 T.zero_le)<=12*sqrt K:=by
  dsimp [b,st];rw [activeBeta_zero];linarith [zPot_le_sqrt_K (hp 0 T.zero_le).1 (hp 0 T.zero_le).2]
 have hAb:2*∑ t∈rg.filter B,d t<=η/2*PR+invLogLogSum T/(2*η)*∑ i∈E,1/Δ i:=by
  let D:=∑ i∈E,1/Δ i;let C n:=1/(((n+1:ℕ):ℝ)*sa_l (n+1)^2)
  let R t:=if ht:t+1<T then ∑ i∈E,Δ i*p (t+1) ht.le i else 0
  have ht t (ha:t∈rg.filter B):2*d t<=η/2*R t+C t*(D/(2*η)):=by
   have ht1:t+1<T:=(by have:=mem_range.mp (mem_filter.mp ha).1;omega)
   have ht0:=Nat.lt_of_succ_lt ht1;dsimp [d,R];rw [dif_pos ht1,dif_pos ht1]
   set p1:=p (t+1) ht1.le;set w:=sqrt ((t+1:ℕ):ℝ)*sa_l (t+1);have hp1:=hp (t+1) ht1.le
   have hbd:b (t+1) ht1.le-b t ht0.le<=1/(2*w):=by
    have h1:b (t+1) ht1.le=bSeq (t+2):=max_eq_right (by simpa [B,ht1] using (mem_filter.mp ha).2)
    have h2:bSeq (t+1)<=b t ht0.le:=le_max_right _ _
    have h3:=(bSeq_sub_bounds (r:=t+1) (by omega)).2
    rw [show 2*sqrt ((t+1:ℕ):ℝ)*log (log (((t+1:ℕ):ℝ)+100))=2*w by dsimp [w,sa_l];ring] at h3;linarith only [h1,h2,h3]
   have hwp:0<w:=mul_pos (sqrt_pos.mpr (by positivity)) (by linarith [sa_l1 (n:=t+1) (by omega)])
   rw [show η/2*(∑ i∈E,Δ i*p1 i)+C t*(D/(2*η))=∑ i∈E,(η/2*Δ i*p1 i+C t/(2*η*Δ i)) by
    rw [mul_sum,show C t*(D/(2*η))=C t/(2*η)*D by ring,mul_sum,<- sum_add_distrib];exact sum_congr rfl fun _ _=>by ring]
   calc 2*((b (t+1) ht1.le-b t ht0.le)*zPot p1)
     <= 2*(1/(2*w)*zPot p1):=sa_ml (mul_le_mul_of_nonneg_right hbd (zPot_nonneg hp1.1 hp1.2)) zero_le_two
    _ = 1/w*zPot p1:=by ring
    _ <= 1/w*∑ i∈E,sqrt (p1 i):=by gcongr;exact lemma4_zPot_le_tail hp1.1 hp1.2 iStar
    _ = ∑ i∈E,sqrt (p1 i)*(1/w):=by rw [mul_sum];exact sum_congr rfl fun _ _=>mul_comm _ _
    _ <= _:=sum_le_sum fun i hi=>by
      have ham:=amgm_weighted (a:=sqrt (p1 i)) (b:=1/w) (mul_pos (half_pos hη) (hΔ_pos i hi))
      rw [sq_sqrt (hp1.1 i),div_pow,one_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),show C t/(4*(η/2*Δ i))=C t/(2*η*Δ i) by ring] at ham
      simpa [mul_assoc] using ham
  have hDn:0<=D:=sum_nonneg fun i hi=>div_nonneg zero_le_one (hΔ_pos i hi).le
  have h2:∑ t∈rg,R t<=PR:=by
   rw [show PR=∑ t∈range T,if ht:t<T then ∑ i∈E,Δ i*p t ht.le i else 0 by
    dsimp [PR,pathIntRegret];rw [<- Fin.sum_univ_eq_sum_range];exact sum_congr rfl fun t _=>by rw [dif_pos t.2],
    show range T=range ((T-1)+1) by congr 1;omega,sum_range_succ',dif_pos (by omega)]
   linarith [sum_nonneg fun i hi=>mul_nonneg (hΔ_pos i hi).le ((hp 0 (by omega)).1 i)]
  calc 2*∑ t∈rg.filter B,d t = ∑ t∈rg.filter B,2*d t:=mul_sum _ _ _
   _ <= ∑ t∈rg.filter B,(η/2*R t+C t*(D/(2*η))):=sum_le_sum ht
   _ <= ∑ t∈rg,(η/2*R t+C t*(D/(2*η))):=sa_ss (filter_subset _ _) fun t _ _=>
      add_nonneg (mul_nonneg (half_pos hη).le (by dsimp [R];split_ifs with h1;exact sum_nonneg fun i hi=>mul_nonneg (hΔ_pos i hi).le ((hp (t+1) h1.le).1 i);exact le_rfl)) (by dsimp [C];positivity)
   _ = η/2*∑ t∈rg,R t+invLogLogSum T/(2*η)*D:=by rw [sum_add_distrib,<- mul_sum,<- sum_mul];change _+invLogLogSum T*(D/(2*η))=_;ring
   _ <= _:=by gcongr
 have hAU:2*∑ t∈rg.filter (fun t=>¬B t),d t<=65*sqrt K+η/2*PR+8*(K:ℝ)*sa_l T^2/(η*Δmin):=by
  let AU:=rg.filter fun t=>¬B t;have hK0:(0:ℝ)<K:=(by exact_mod_cast (by omega:0<K))
  let q s:=if hs:s<T then 1-p s hs.le iStar else 0;let ST:=∑ s∈range T,q s
  have hq0 s:0<=q s:=by
   dsimp [q];split_ifs with hs;linarith [(single_le_sum (fun j _=>(hp s hs.le).1 j) (mem_univ iStar)).trans_eq (hp s hs.le).2];exact le_rfl
  have hS0:0<=ST:=sum_nonneg fun s _=>hq0 s
  have hDS:Δmin*ST<=PR:=by
   rw [show ST=∑ t:Fin T,∑ i∈E,p t.1 t.2.le i by
    dsimp [ST];rw [<- Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun t _=>by dsimp [q];rw [dif_pos t.2];linarith [(hp t.1 t.2.le).2,add_sum_erase univ (p t.1 t.2.le) (mem_univ iStar)],mul_sum]
   exact sum_le_sum fun t _=>by rw [mul_sum];exact sum_le_sum fun i hi=>mul_le_mul_of_nonneg_right (hΔmin_le i hi) ((hp t.1 t.2.le).1 i)
  let Si:Finset (Fin T):=univ.filter fun s=>bSeq (s.1+1)<sqrt (st s.1 s.2.le).U
  have h0s:(⟨0,by omega⟩:Fin T)∈Si:=by
   simp only [Si,mem_filter,mem_univ,true_and,st,runState,initState];rw [show (36:ℝ)=6^2 by norm_num,sqrt_sq (by norm_num)];exact bSeq_one_lt_six
  let m:=Si.sup' ⟨⟨0,by omega⟩,h0s⟩ fun s=>s.1
  obtain ⟨sm,hsm,hse⟩:=exists_mem_eq_sup' ⟨⟨0,by omega⟩,h0s⟩ fun s:Fin T=>s.1
  have hmT:m<T:=(by dsimp [m];rw [hse];exact sm.2);set U:=(st m hmT.le).U
  have hU0:0<=U:=(by dsimp [U];linarith [(runState_valid hK m fun s=>hist ⟨s.1,s.2.trans_le hmT.le⟩).U_ge])
  have hmg:bSeq (m+1)<sqrt U:=(by simpa [U,hse.symm] using (mem_filter.mp hsm).2)
  have hAs:AU ⊆ range m:=fun t ht=>by
   have ht1:t+1<T:=(by have:=mem_range.mp (mem_filter.mp ht).1;omega)
   have:t+1<=m:=le_sup' (fun s:Fin T=>s.1) (mem_filter.mpr ⟨mem_univ _,by simpa [B,ht1,not_le] using (mem_filter.mp ht).2⟩:(⟨t+1,ht1⟩:Fin T)∈Si)
   exact mem_range.mpr (by omega)
  have hAUU:2*∑ t∈AU,d t<=2*sqrt K*sqrt U:=by
   let u n:=if hn:n<=T then sqrt (st n hn).U else 0
   have ht t (ht:t∈AU):d t<=sqrt K*(u (t+1)-u t):=by
    have ht1:t+1<T:=(by have:=mem_range.mp (mem_filter.mp ht).1;omega)
    have ht0:=Nat.lt_of_succ_lt ht1;dsimp [d];rw [dif_pos ht1]
    have hdn:0<=b (t+1) ht1.le-b t ht0.le:=sub_nonneg.mpr (activeBeta_mono_step hK t fun s=>hist ⟨s.1,s.2.trans_le ht1.le⟩)
    have hdl:b (t+1) ht1.le-b t ht0.le<=u (t+1)-u t:=by
     have h1:b (t+1) ht1.le=sqrt (st (t+1) ht1.le).U:=max_eq_left (by simpa [B,ht1,not_le] using (mem_filter.mp ht).2:bSeq (t+2)<_).le
     have h2:sqrt (st t ht0.le).U<=b t ht0.le:=le_max_left _ _;simp only [u,dif_pos ht1.le,dif_pos ht0.le];linarith
    nlinarith only [hdn,hdl,zPot_le_sqrt_K (hp (t+1) ht1.le).1 (hp (t+1) ht1.le).2,sqrt_nonneg (K:ℝ)]
   have hsum:∑ t∈AU,d t<=sqrt K*(sqrt U-u 0):=
    (sum_le_sum ht).trans ((sa_ss hAs fun t ht _=>by
     have ht1:t+1<=T:=(by have:=mem_range.mp ht;omega);simp only [u,dif_pos ht1,dif_pos (Nat.le_of_succ_le ht1)]
     exact mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr (sqrt_le_sqrt (runState_U_mono hK t fun s=>hist ⟨s.1,s.2.trans_le ht1⟩)))).trans_eq
     (by rw [<- mul_sum,sum_range_sub u m,show u m=sqrt U by simp [u,U,hmT.le]]))
   have:0<=u 0:=(by simp [u]);nlinarith only [hsum,this,sqrt_nonneg (K:ℝ)]
  have hUs n (hn:n<=T):(st n hn).U=36+∑ s∈range n,if hs:s<T then zPot (p s hs.le)/sqrt K else 0:=by
   induction n with
   | zero => simp [st,runState,initState]
   | succ n ih =>
    have hn':=Nat.le_of_succ_le hn;rw [sum_range_succ,dif_pos (Nat.lt_of_succ_le hn)]
    change (st n hn').U+zPot (p n hn')/sqrt K=_;rw [ih hn'];ring
  refine hAUU.trans ?_
  by_cases hs:m+1<1000
  . have hUl:U<=36+(m:ℝ):=by
     rw [show U=_ from hUs m hmT.le]
     have:∑ s∈range m,(if hs:s<T then zPot (p s hs.le)/sqrt K else 0)<=m:=
      (sum_le_sum fun s _=>by split_ifs with h1;exact (div_le_one (sqrt_pos.mpr hK0)).mpr (zPot_le_sqrt_K (hp s h1.le).1 (hp s h1.le).2);exact zero_le_one).trans_eq (by simp)
     linarith only [this]
    have hsq:sqrt U<=65/2:=(sqrt_le_left (by norm_num)).mpr (by have:(m:ℝ)<1000:=(by exact_mod_cast (by omega:m<1000));linarith only [hUl,this])
    have hpr:0<=PR:=sum_nonneg fun t _=>sum_nonneg fun i hi=>mul_nonneg (hΔmin_pos.trans_le (hΔmin_le i hi)).le ((hp t.1 t.2.le).1 i)
    have h1:2*sqrt K*sqrt U<=65*sqrt K:=(by nlinarith only [hsq,sqrt_nonneg (K:ℝ)])
    have h2:0<=η/2*PR:=(by positivity);have h3:0<=8*(K:ℝ)*sa_l T^2/(η*Δmin):=(by positivity);linarith only [h1,h2,h3]
  . push_neg at hs
    have h72:72<U:=(by nlinarith only [bSeq_1000_sq_gt_72,bSeq_mono (by norm_num) hs,hmg,bSeq_pos (r:=1000) (by omega),sq_sqrt hU0])
    have hUc:U<=36+sqrt ((m:ℝ)*ST):=by
     rw [show U=_ from hUs m hmT.le]
     have hcs:=sum_mul_sq_le_sq_mul_sq (range m) (fun _=>(1:ℝ)) fun s=>sqrt (q s)
     simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hcs
     have hsq:∑ s∈range m,sqrt (q s)^2<=ST:=(by rw [sum_congr rfl fun s _=>sq_sqrt (hq0 s)];exact sa_ss (range_mono hmT.le) fun s _ _=>hq0 s)
     have hrt:=sqrt_le_sqrt (hcs.trans (sa_ml hsq (Nat.cast_nonneg m)));rw [sqrt_sq (sum_nonneg fun _ _=>sqrt_nonneg _)] at hrt
     have hle:=sum_le_sum fun s (hs:s∈range m)=>show (if hs:s<T then zPot (p s hs.le)/sqrt K else 0)<=sqrt (q s) by
      have hsT:=(mem_range.mp hs).trans hmT;dsimp [q];rw [dif_pos hsT,dif_pos hsT,div_le_iff₀ (sqrt_pos.mpr hK0)]
      linarith only [lemma4_zPot_le_tail (hp s hsT.le).1 (hp s hsT.le).2 iStar,lemma4_tail_le_sqrt_K_mul (hp s hsT.le).1 (hp s hsT.le).2 iStar]
     linarith only [hle,hrt]
    set L:=sa_l T;have hLp:0<L:=(by linarith [sa_l1 (n:=T) (by omega)])
    have hUd:(m:ℝ)/L^2<U:=by
     have hbsq:bSeq (m+1)^2<U:=(by nlinarith only [hmg,bSeq_pos (r:=m+1) (by omega),sq_sqrt hU0])
     rw [show bSeq (m+1)^2=((m+1:ℕ):ℝ)/sa_l (m+1)^2 by unfold bSeq bSeqFun sa_l;rw [div_pow,sq_sqrt (Nat.cast_nonneg _)]] at hbsq
     have hLm:0<sa_l (m+1):=(by linarith [sa_l1 (n:=m+1) (by omega)])
     have h1:(m:ℝ)/L^2<=((m+1:ℕ):ℝ)/sa_l (m+1)^2:=(by have:=sa_lm (by omega:1<=m+1) hmT;gcongr;exact_mod_cast Nat.le_succ m)
     exact h1.trans_lt hbsq
    have hmp:(0:ℝ)<m:=(by exact_mod_cast (by omega:0<m))
    have hrm:sqrt (m:ℝ)<2*L^2*sqrt ST:=lt_of_mul_lt_mul_left (by
     have h1:(m:ℝ)<2*L^2*sqrt (m:ℝ)*sqrt ST:=by
      have hU2:U<=2*(sqrt (m:ℝ)*sqrt ST):=(by rw [<- sqrt_mul hmp.le];linarith only [h72,hUc])
      have:=(div_lt_iff₀ (sq_pos_of_pos hLp)).mp (hUd.trans_le hU2);linarith only [this]
     rw [mul_self_sqrt hmp.le];linarith only [h1]) (sqrt_nonneg _)
    have hUl:U<=4*L^2*ST:=(by rw [sqrt_mul hmp.le] at hUc;nlinarith only [h72,hUc,hrm,mul_self_sqrt hS0,sqrt_nonneg ST])
    have hrU:sqrt U<=2*L*sqrt ST:=(sqrt_le_left (by positivity)).mpr (by nlinarith only [hUl,sq_sqrt hS0])
    have ham:=amgm_weighted (a:=sqrt ST) (b:=4*sqrt K*L) (c:=η/2*Δmin) (mul_pos (half_pos hη) hΔmin_pos)
    rw [sq_sqrt hS0,show (4*sqrt K*L)^2/(4*(η/2*Δmin))=8*(K:ℝ)*L^2/(η*Δmin) by rw [mul_pow,mul_pow,sq_sqrt hK0.le];field_simp [hη.ne',hΔmin_pos.ne'];ring] at ham
    have h1:=sa_ml hrU (by positivity:0<=2*sqrt K);have h2:=sa_ml hDS (half_pos hη).le;have h3:0<=65*sqrt K:=(by positivity);linarith only [h1,ham,h2,h3]
 change 2*b 0 T.zero_le*zPot (p 0 T.zero_le)+2*∑ t∈rg,d t<=_
 rw [<- sum_filter_add_sum_filter_not rg B d];dsimp [sa_l] at hAU;linarith only [h0,hAb,hAU]
lemma inv_le_log_sub_pred {n : ℕ} (hn : 2 ≤ n) : 1 / (n : ℝ) ≤ log (n : ℝ) - log ((n - 1 : ℕ) : ℝ) := by
 have hnp:(0:ℝ)<n:=(by exact_mod_cast (by omega:0<n));have hm:(0:ℝ)<(n-1:ℕ):=(by exact_mod_cast (by omega:0<n-1))
 have hc:((n-1:ℕ):ℝ)=(n:ℝ)-1:=(by rw [Nat.cast_sub (by omega:1<=n),Nat.cast_one]);have hl:=log_le_sub_one_of_pos (div_pos hm hnp)
 rw [log_div hm.ne' hnp.ne',hc,show ((n:ℝ)-1)/(n:ℝ)-1=-(1/(n:ℝ)) by field_simp [hnp.ne'];ring] at hl;rw [hc];linarith only [hl]
lemma harmonic_Ico_le_log {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
 ∑ t ∈ Ico a b, (1 / (t : ℝ)) ≤ log ((b - 1 : ℕ) : ℝ) - log ((a - 1 : ℕ) : ℝ) := by
 induction b with
 | zero => omega
 | succ b ih =>
  rcases eq_or_lt_of_le hab with rfl | hlt
  . simp
  . have hle:=Nat.lt_succ_iff.mp hlt;rw [sum_Ico_succ_top hle];simp only [Nat.add_sub_cancel];linarith only [ih hle,inv_le_log_sub_pred (n:=b) (by omega)]
lemma harmonic_Ico_le_log_top {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : ∑ t ∈ Ico a b, (1 / (t : ℝ)) ≤ log (b : ℝ) := by
 linarith only [harmonic_Ico_le_log ha hab,log_le_log (by exact_mod_cast (by omega:0<b-1):(0:ℝ)<(b-1:ℕ)) (by exact_mod_cast Nat.sub_le b 1:((b-1:ℕ):ℝ)<=b),log_nonneg (by exact_mod_cast (by omega:1<=a-1):(1:ℝ)<=(a-1:ℕ))]
lemma log_log_div_sqrt_le {u : ℝ} (hu : 1 < u) : (log u) ^ 2 ≤ 16 * sqrt u := by
 have hup:0<u:=(by linarith);have hq:=log_le_sub_one_of_pos (rpow_pos_of_pos hup (1/4:ℝ));rw [log_rpow hup] at hq
 have hsq:=pow_le_pow_left₀ (log_nonneg hu.le) (by linarith only [hq]:log u<=4*u^(1/4:ℝ)) 2
 have hr:(u^(1/4:ℝ))^2=sqrt u:=(by rw [<- rpow_natCast,<- rpow_mul hup.le,sqrt_eq_rpow];norm_num)
 linarith only [hsq,hr,show (4*u^(1/4:ℝ))^2=16*(u^(1/4:ℝ))^2 by ring]
lemma tendsto_invLogLogSum_div_log : Tendsto (fun T : ℕ => invLogLogSum T / log (T : ℝ)) atTop (nhds 0) := by
 rw [Metric.tendsto_atTop];intro e he;obtain ⟨M0,hM0⟩:=exists_nat_gt (exp (exp (sqrt (2/e))))
 let M:=max M0 2;have:=le_max_right M0 2
 have hMl:sqrt (2/e)<sa_l M:=by
  have h1:=log_lt_log (exp_pos _) (by linarith [(by exact_mod_cast le_max_left M0 2:(M0:ℝ)<=M)]:exp (exp (sqrt (2/e)))<(M:ℝ)+100)
  rw [log_exp] at h1;have h2:=log_lt_log (exp_pos _) h1;rwa [log_exp] at h2
 have hMi:1/sa_l M^2<=e/2:=by
  have hsq:2/e<=sa_l M^2:=(by nlinarith only [hMl,sqrt_nonneg (2/e),sq_sqrt (by positivity:0<=2/e)])
  rw [div_le_iff₀ (sq_pos_of_pos ((sqrt_nonneg _).trans_lt hMl))]
  have hm:=sa_ml hsq (half_pos he).le;rw [show e/2*(2/e)=1 by field_simp [he.ne']] at hm;linarith only [hm]
 obtain ⟨N0,hN0⟩:=exists_nat_gt (exp (2*(M:ℝ)/e));refine ⟨max N0 (M+2),fun T hT=>?_⟩
 have:=(le_max_right N0 (M+2)).trans hT
 have hlT:2*(M:ℝ)/e<log (T:ℝ):=(by simpa [log_exp] using log_lt_log (exp_pos _) (hN0.trans_le (by exact_mod_cast (le_max_left _ _).trans hT)))
 have hlp:0<log (T:ℝ):=log_pos (by exact_mod_cast (by omega:1<T))
 have hI0:0<=invLogLogSum T:=sum_nonneg fun _ _=>by positivity
 let f n:=1/(((n+1:ℕ):ℝ)*sa_l (n+1)^2);let s:=Ico M (T-1)
 have hI:invLogLogSum T<=(M:ℝ)+(e/2)*log (T:ℝ):=by
  change ∑ t∈range (T-1),f t<=_
  rw [show range (T-1)=range M ∪ s by ext x;simp only [s,mem_range,mem_union,mem_Ico];omega,
   sum_union (disjoint_left.mpr fun x h1 h2=>by simp only [s,mem_range,mem_Ico] at h1 h2;omega)]
  have hhd:∑ t∈range M,f t<=M:=(sum_le_sum fun t _=>by
   have:(1:ℝ)<=(t+1:ℕ):=(by exact_mod_cast (by omega:1<=t+1));have:=sa_l1 (n:=t+1) (by omega)
   exact div_le_one_of_le₀ (by nlinarith) (by nlinarith)).trans_eq (by simp)
  have htl:∑ t∈s,f t<=(e/2)*log (T:ℝ):=by
   have ht:∑ t∈s,f t<=∑ t∈s,(e/2)*(1/((t+1:ℕ):ℝ)):=sum_le_sum fun t ht=>by
    have hllp:0<sa_l M:=(by linarith [sa_l1 (n:=M) (by omega)])
    have hle:=sa_lm (a:=M) (b:=t+1) (by omega) (by have:=(mem_Ico.mp ht).1;omega)
    have hinv:1/sa_l (t+1)^2<=e/2:=(by gcongr:1/sa_l (t+1)^2<=1/sa_l M^2).trans hMi
    rw [show f t=(1/sa_l (t+1)^2)*(1/((t+1:ℕ):ℝ)) by dsimp [f];ring];gcongr
   have hsh:∑ t∈s,(1/((t+1:ℕ):ℝ))=∑ r∈Ico (M+1) T,(1/(r:ℝ)):=by
    rw [show T=T-1+1 by omega,<- sum_Ico_add (fun r:ℕ=>1/(r:ℝ)) M (T-1) 1];exact sum_congr rfl fun _ _=>by rw [add_comm]
   exact ht.trans (by rw [<- mul_sum,hsh];exact sa_ml (harmonic_Ico_le_log_top (by omega) (by omega)) (half_pos he).le)
  linarith only [hhd,htl]
 rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hI0 hlp.le),div_lt_iff₀ hlp]
 have hlt:=(div_lt_iff₀ he).mp hlT;linarith only [hI,hlt]
lemma tendsto_loglog_sq_div_log : Tendsto (fun T : ℕ => (log (log ((T : ℝ) + 100))) ^ 2 / log (T : ℝ)) atTop (nhds 0) := by
 rw [Metric.tendsto_atTop];intro e he;obtain ⟨N0,hN0⟩:=exists_nat_gt (exp ((32/e)^2));refine ⟨max N0 100,fun T hT=>?_⟩
 have hT1:(100:ℝ)<=T:=(by exact_mod_cast (le_max_right _ _).trans hT);have hlp:0<log (T:ℝ):=log_pos (by linarith)
 have hrg:32/e<sqrt (log (T:ℝ)):=(lt_sqrt (by positivity)).mpr (by simpa [log_exp] using log_lt_log (exp_pos _) (hN0.trans_le (by exact_mod_cast (le_max_left _ _).trans hT)))
 have hn:(log (log ((T:ℝ)+100)))^2<=16*sqrt 2*sqrt (log (T:ℝ)):=by
  have h2:=sqrt_le_sqrt (by simpa [log_pow] using log_le_log (by linarith) (by nlinarith:(T:ℝ)+100<=(T:ℝ)^2):log ((T:ℝ)+100)<=2*log (T:ℝ))
  rw [sqrt_mul (by norm_num)] at h2
  linarith only [h2,log_log_div_sqrt_le (u:=log ((T:ℝ)+100)) (by linarith [log_101_gt_four,log_le_log (by norm_num:(0:ℝ)<101) (by linarith:(101:ℝ)<=(T:ℝ)+100)])]
 rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (sq_nonneg _) hlp.le),div_lt_iff₀ hlp]
 have h2:=mul_lt_mul_of_pos_right (by have:=(div_lt_iff₀ he).mp hrg;linarith only [this]:32<e*sqrt (log (T:ℝ))) (sqrt_pos.mpr hlp)
 rw [mul_assoc,mul_self_sqrt hlp.le] at h2;nlinarith only [hn,(by rw [sqrt_lt' (by norm_num)];norm_num:sqrt 2<2),h2,sqrt_pos.mpr hlp]
def chiBound {K : ℕ} (hK : 2 ≤ K) (ε : ℝ) (γ : Fin K → ℝ) : ℝ :=
 let hne : (univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
 max (univ.sup' hne (fun i => 1 / (2 * (1 - ε) * γ i)))
  (univ.sup' hne (fun i => univ.sup' hne (fun j => 1 / (4 * (1 - ε) * sqrt (γ i * γ j)))))
lemma chiBound_le_sixth {K : ℕ} (hK : 2 ≤ K) {ε : ℝ} (hε4 : ε ≤ 1 / 4) {γ : Fin K → ℝ} (hγ4 : ∀ i, 4 ≤ γ i) :
 chiBound hK ε γ ≤ 1 / 6 := max_le (sup'_le _ _ fun i _=>one_div_le_one_div_of_le (by norm_num) (by nlinarith [hγ4 i]))
  (sup'_le _ _ fun i _=>sup'_le _ _ fun j _=>one_div_le_one_div_of_le (by norm_num) (by
   have h1:=hγ4 i;have h2:=hγ4 j;have:4<=sqrt (γ i*γ j):=(le_sqrt (by norm_num) (by nlinarith)).mpr (by nlinarith);nlinarith))
theorem lemma8_lb_stability {K : ℕ} (hK : 2 ≤ K) {t : ℕ} {st : PolicyState K} (hv : ValidState hK t st)
 (hm : mStar K hK ≤ epochOf (t + 1)) {ℓ : Fin K → ℝ} (hℓ : ∀ i, ℓ i ∈ Set.Icc (0 : ℝ) 1) (iStar : Fin K) :
 let γ := activeGamma hK t st; let p := activeP hK t st; let ε := epsSeq (t + 1); let χ := chiBound hK ε γ
 ∑ j : Fin K, activePtilde hK t st j * stabVal (activeBeta t st) γ p (estLoss hK t st (j, ℓ j)) ≤
  ((1 + χ) / (8 * (1 - ε))) * ∑ i ∈ univ.erase iStar, p i * (1 / γ i + 1 / (2 * sqrt (γ i * γ iStar))) := by
 intro g p e c;set b:=activeBeta t st;set pt:=activePtilde hK t st
 have hb:0<b:=lt_of_lt_of_le (by norm_num) (activeBeta_ge_six hv.U_ge)
 have hg4 i:4<=g i:=((activeGamma_valid hK hv).2.2.1 hm i).1;have hg i:0<g i:=(by linarith [hg4 i])
 have hp:∀ i,0<p i:=ftrlDist_pos hK st.Lhat hb fun i=>(hg i).le
 have hp0 i:0<=p i:=(hp i).le;have hp1:∑ i,p i=1:=ftrlDist_sum_one hK st.Lhat hb fun i=>(hg i).le
 have he0:0<e:=epsSeq_pos (by omega);have he4:e<=1/4:=epsSeq_le_quarter (t+1);have he1:0<1-e:=(by linarith)
 have hq:∀ i,0<pt i:=mixDist_pos hK hp0 he0 (by linarith);have hr:∀ i,p i/pt i<=1/(1-e):=p_div_mixDist_le hK hp0 he0 (by linarith)
 let v i:=p i^2/g i;let V:=∑ k:Fin K,v k
 have hv1 i:0<v i:=div_pos (sq_pos_of_pos (hp i)) (hg i);have hV:0<V:=sum_pos (fun i _=>hv1 i) ⟨⟨0,by omega⟩,mem_univ _⟩
 have hm1 i:0<=1-v i/V:=sub_nonneg.mpr ((div_le_one hV).mpr (single_le_sum (fun k _=>(hv1 k).le) (mem_univ i)))
 have h0e:0<=1/(1-e):=div_nonneg zero_le_one he1.le
 have hc0:0<=c:=(div_nonneg zero_le_one (mul_nonneg (by linarith) (hg ⟨0,by omega⟩).le)).trans ((le_sup' (fun i=>1/(2*(1-e)*g i)) (mem_univ _)).trans (le_max_left _ _))
 have ha j:stabVal b g p (estLoss hK t st (j,ℓ j))<=((1+c)/2)*(((ℓ j-1/2)/pt j)^2*v j*(1-v j/V)):=by
  have hd:|ℓ j-1/2|<=1/2:=abs_le.mpr ⟨by linarith [(hℓ j).1],by linarith [(hℓ j).2]⟩
  set d:=ℓ j-1/2;set a:=d/pt j;set cs:=(v j/V)*a;let y i:=(if i=j then a else 0)-cs
  refine stabVal_le hp hp1 fun u hu hu1=>?_;rw [stabObj_shift b g p _ u hp1 hu1 (1/2+cs)]
  have hy i:estLoss hK t st (j,ℓ j) i-(1/2+cs)=y i:=by
   dsimp [estLoss,stepBaseline,y,a,d];rw [if_neg (by omega)];by_cases h:i=j <;> simp [pt,h]
  have hc i:(estLoss hK t st (j,ℓ j) i-(1/2+cs))*(p i-u i)-(b*dTs (u i) (p i)+g i*dLB (u i) (p i))<=((1+c)/2)*(v i*y i^2):=by
   rw [hy i];set x:=p i*y i/g i;have gi:=hg i
   have hx:|x|<=c:=by
    by_cases hij:i=j
    . subst hij;refine (le_trans ?_ (le_sup' (fun k=>1/(2*(1-e)*g k)) (mem_univ i))).trans (le_max_left _ _)
      rw [show x=p i/pt i*d*(1-v i/V)/g i by dsimp [x,y,cs,a];rw [if_pos rfl];ring,
       abs_div,abs_mul,abs_mul,abs_of_pos (div_pos (hp i) (hq i)),abs_of_nonneg (hm1 i),abs_of_pos gi]
      have hn:=(mul_le_of_le_one_right (mul_nonneg (div_nonneg (hp0 i) (hq i).le) (abs_nonneg d)) (sub_le_self 1 (div_pos (hv1 i) hV).le)).trans (mul_le_mul (hr i) hd (abs_nonneg d) h0e)
      exact (div_le_div_of_nonneg_right hn gi.le).trans_eq (by field_simp [he1.ne',gi.ne'])
    . have gj:=hg j;have qj:=hq j;have sg:=sqrt_pos.mpr (mul_pos gi gj)
      have hrt:sqrt (v i*v j)/V<=1/2:=by
       have:v i+v j<=V:=(sum_pair hij).symm.trans_le (sa_ss (subset_univ _) fun k _ _=>(hv1 k).le)
       rw [div_le_div_iff₀ hV (by norm_num),sqrt_mul (hv1 i).le];nlinarith only [this,sq_nonneg (sqrt (v i)-sqrt (v j)),sq_sqrt (hv1 i).le,sq_sqrt (hv1 j).le]
      have re:sqrt (v i*v j)=p i*p j/sqrt (g i*g j):=by
       dsimp [v];rw [show p i^2/g i*(p j^2/g j)=(p i*p j)^2/(g i*g j) by ring,sqrt_div (sq_nonneg _),sqrt_sq (mul_nonneg (hp0 i) (hp0 j))]
      let f a b:=1/(4*(1-e)*sqrt (g a*g b))
      refine (le_trans ?_ ((le_sup' (f i) (mem_univ j)).trans (le_sup' (fun k=>univ.sup' ⟨⟨0,by omega⟩,mem_univ _⟩ (f k)) (mem_univ i)))).trans (le_max_right _ _)
      rw [show |x|=p j/pt j*|d|/sqrt (g i*g j)*(sqrt (v i*v j)/V) by
       rw [show x=-(p i*p j^2*d/(g i*g j*V*pt j)) by dsimp [x,y,cs,a,v];rw [if_neg hij];ring,
        abs_neg,abs_div,abs_mul,abs_mul,abs_of_pos (hp i),abs_of_pos (sq_pos_of_pos (hp j)),abs_of_pos (mul_pos (mul_pos (mul_pos gi gj) hV) qj),re]
       field_simp [gi.ne',gj.ne',hV.ne',qj.ne',sg.ne'];rw [sq_sqrt (mul_pos gi gj).le];ring]
      exact (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul (hr j) hd (abs_nonneg d) h0e) sg.le) hrt (div_nonneg (sqrt_nonneg _) hV.le) (div_nonneg (mul_nonneg h0e (by norm_num)) sg.le)).trans_eq
       (by dsimp [f];field_simp [he1.ne',sg.ne'];ring)
   have xq:|x|<=1/4:=hx.trans ((chiBound_le_sixth hK he4 hg4).trans (by norm_num))
   have h2:g i*(x^2/2*(1+|x|))<=((1+c)/2)*(v i*y i^2):=by
    rw [show ((1+c)/2)*(v i*y i^2)=g i*(x^2/2*(1+c)) by dsimp [x,v];field_simp [gi.ne']]
    exact sa_ml (sa_ml (add_le_add_left hx 1) (div_nonneg (sq_nonneg x) (by norm_num))) gi.le
   exact (sub_le_sub_left (le_add_of_nonneg_left (mul_nonneg hb.le (dTs_nonneg (hu i).le (hp i)))) _).trans ((lemma3_lb_dual (hp i) gi (hu i) (by linarith only [(abs_le.mp xq).1])).trans ((sa_ml (lemma3_log_taylor xq) gi.le).trans h2))
  have hq':∑ i:Fin K,v i*y i^2=a^2*v j*(1-v j/V):=by
   have he i:v i*y i^2=(if i=j then v j*a^2 else 0)-2*cs*(if i=j then v j*a else 0)+v i*cs^2:=(by by_cases h:i=j <;> simp [y,h];ring)
   simp_rw [he,sum_add_distrib,sum_sub_distrib,<- mul_sum,<- sum_mul];simp only [sum_ite_eq',mem_univ,↓reduceIte]
   change v j*a^2-2*cs*(v j*a)+V*cs^2=_;dsimp [cs];field_simp [hV.ne'];ring
  exact (sum_le_sum fun i _=>hc i).trans_eq (by rw [<- mul_sum,hq'])
 have hj j:pt j*stabVal b g p (estLoss hK t st (j,ℓ j))<=((1+c)/(8*(1-e)))*((p j/g j)*(1-v j/V)):=by
  have hd2:(ℓ j-1/2)^2<=1/4:=(by nlinarith only [(hℓ j).1,(hℓ j).2])
  calc _ <= pt j*(((1+c)/2)*(((ℓ j-1/2)/pt j)^2*v j*(1-v j/V))):=sa_ml (ha j) (hq j).le
   _ = ((1+c)/2)*((ℓ j-1/2)^2*(p j/pt j))*((p j/g j)*(1-v j/V)):=by dsimp [v];field_simp [(hq j).ne',(hg j).ne']
   _ <= ((1+c)/2)*((1/4)*(1/(1-e)))*((p j/g j)*(1-v j/V)):=
      mul_le_mul_of_nonneg_right (sa_ml (mul_le_mul hd2 (hr j) (div_nonneg (hp0 j) (hq j).le) (by norm_num)) (by linarith only [hc0])) (mul_nonneg (div_nonneg (hp0 j) (hg j).le) (hm1 j))
   _ = _:=by field_simp [he1.ne'];ring
 calc _ <= ((1+c)/(8*(1-e)))*∑ j:Fin K,(p j/g j)*(1-v j/V):=by rw [mul_sum];exact sum_le_sum fun j _=>hj j
  _ <= ((1+c)/(8*(1-e)))*∑ i∈univ.erase iStar,(p i/g i)*(1+1/2*sqrt (g i/g iStar)):=
     sa_ml (lemma4_simplex_shift hp0 hp1 hg iStar) (div_nonneg (by linarith only [hc0]) (by linarith only [he1]))
  _ = _:=by
     congr 1;exact sum_congr rfl fun i _=>by
      rw [sqrt_div (hg i).le,sqrt_mul (hg i).le];field_simp [(hg i).ne',(sqrt_pos.mpr (hg i)).ne',(sqrt_pos.mpr (hg iStar)).ne'];linear_combination p i*mul_self_sqrt (hg i).le
end
section
private abbrev sb_oH {K T:ℕ} (l:Fin T->Fin K->ℝ) {t:ℕ} (a:Fin t->Fin K):=obsHistory (finObliviousAdv l) a
private abbrev sb_dE {K T:ℕ} (hK:2<=K) (l:Fin T->Fin K->ℝ) (t:ℕ):=detExpect (policyPi K hK) (finObliviousAdv l) t
private abbrev sb_rS {K:ℕ} (hK:2<=K) (t:ℕ) (h:Fin t->Fin K × ℝ):=runState hK t h
private abbrev sb_pA:=@prefixActs
private abbrev sb_pL:=@prefixLoss
private abbrev sb_mc:=@measurable_const
private abbrev sb_ml:=@mul_le_mul_of_nonneg_left
private abbrev sb_if:=@integrable_finset_sum
private abbrev sb_is:=@integral_finset_sum
private abbrev sb_ic:=@integrable_const
private abbrev sb_od:=@one_div_le_one_div_of_le
private abbrev sb_pl:=@pow_le_pow_left₀
private abbrev sb_pr:=@pow_le_pow_right₀
private abbrev sb_nn:=@Nat.cast_nonneg
private abbrev sb_L:=@lossMeasure
private abbrev sb_dM:=@detExpect_mono
private abbrev sb_aV:=@activeGamma_valid
private abbrev sb_rV:=@runState_valid
private lemma sb_ind (P:Prop):0<=(if P then (0:ℝ) else 1)/\(if P then (0:ℝ) else 1)<=1:=by split_ifs <;> norm_num
private lemma sb_Icc {a b:ℕ} (h:a<=b+1):Icc a (b+1)=insert (b+1) (Icc a b):=by ext x;simp only[mem_Icc,mem_insert];omega
def pullCount {K T:ℕ} (acts:Fin T->Fin K) (i:Fin K):ℕ:=(univ.filter fun s:Fin T=>acts s=i).card
private abbrev sb_N:=@pullCount
def lossSum {K T:ℕ} (ℓ:Fin T->Fin K->ℝ) (acts:Fin T->Fin K) (i:Fin K):ℝ:=∑ s:Fin T,if acts s=i then clamp01 (ℓ s i) else 0
lemma pullCount_le_len {K T:ℕ} (acts:Fin T->Fin K) (i:Fin K):pullCount acts i<=T:=(card_le_card (filter_subset _ _)).trans_eq (by simp)
lemma lossSum_sub_mean_abs_le {K T:ℕ} (E:StochEnv K) (ℓ:Fin T->Fin K->ℝ) (acts:Fin T->Fin K) (i:Fin K):
 |lossSum ℓ acts i-E.mean i*(pullCount acts i:ℝ)|<=(pullCount acts i:ℝ):=by
 have h0:0<=lossSum ℓ acts i:=sum_nonneg fun s _=>by split_ifs;exact (clamp01_mem _).1;rfl
 have h1:lossSum ℓ acts i<=pullCount acts i:=by unfold lossSum pullCount;rw[card_filter,Nat.cast_sum];exact sum_le_sum fun s _=>by by_cases h:acts s=i <;> simp[h,(clamp01_mem _).2]
 have ⟨m1,m2⟩:=E.mean_mem_Icc i;rw[abs_le];constructor <;> nlinarith[sb_nn (α:=ℝ) (pullCount acts i)]
lemma integral_lossMeasure_const {K T:ℕ} (E:StochEnv K) (c:ℝ):∫ _ℓ,c ∂(lossMeasure E T)=c:=by rw[integral_const];simp[Measure.real]
lemma runState_gamma_eq_activeGamma_pred {K:ℕ} (hK:2<=K) {t:ℕ} (ht:1<=t) (hist:Fin t->Fin K × ℝ):
 (runState hK t hist).gamma=activeGamma hK (t-1) (runState hK (t-1) (fun s=>hist ⟨s.1,by omega⟩)):=by cases t with|zero=>omega|succ _=>rfl
lemma runState_N_obsHistory {K T:ℕ} (hK:2<=K) (ℓ:Fin T->Fin K->ℝ) (acts:Fin T->Fin K) (i:Fin K):
 (runState hK T (obsHistory (finObliviousAdv ℓ) acts)).N i=pullCount acts i:=by rw[runState_N_eq];rfl
lemma runState_S_obsHistory {K T:ℕ} (hK:2<=K) (ℓ:Fin T->Fin K->ℝ) (acts:Fin T->Fin K) (i:Fin K):
 (runState hK T (obsHistory (finObliviousAdv ℓ) acts)).S i=lossSum ℓ acts i:=by
 rw[runState_S_eq];exact sum_congr rfl fun s _=>by simp[obsHistory,finObliviousAdv,s.2];split_ifs with h;rw[h];rfl
lemma stochEnv_mgf_le {K:ℕ} (E:StochEnv K) (i:Fin K) (lam:ℝ):
 ∫ x,exp (lam*(clamp01 (x i)-E.mean i)) ∂E.ν<=exp (lam^2/8):=by
 rw[integral_congr_ae (by filter_upwards [E.support_Icc] with x hx;rw[clamp01_eq_of_mem (hx i)];rfl:
  (fun x=>exp (lam*(clamp01 (x i)-E.mean i))) =ᵐ[E.ν] fun x=>exp (lam*(x i-∫ y,y i ∂E.ν))),
  <-show (↑((‖(1:ℝ)-0‖₊/2)^2:NNReal):ℝ)*lam^2/2=lam^2/8 by simp;ring]
 exact (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ:=E.ν) (X:=fun x:Fin K->ℝ=>x i) (a:=0) (b:=1)
  (measurable_pi_apply i).aemeasurable (by filter_upwards [E.support_Icc] with x hx;exact hx i)).mgf_le lam
private abbrev sb_eM {K T:ℕ} (E:StochEnv K) (i:Fin K) (c:ℝ) (l:Fin T->Fin K->ℝ) (a:Fin T->Fin K):ℝ:=
 exp (c*(lossSum l a i-E.mean i*↑(pullCount a i))-c^2/8*↑(pullCount a i))
private lemma sb_psnoc {K T:ℕ} (p:Fin T->Fin K) (j i:Fin K):
 (pullCount (Fin.snoc p j) i:ℝ)=↑(pullCount p i)+if j=i then 1 else 0:=by
 unfold pullCount;rw[card_filter,card_filter,Fin.sum_univ_castSucc];simp[Fin.snoc_castSucc,Fin.snoc_last]
private lemma sb_int_dE {K T:ℕ} (hK:2<=K) (E:StochEnv K) {f:(Fin T->Fin K->ℝ)->(Fin T->Fin K)->ℝ} {B:ℝ}
 (hm:∀ a,Measurable (fun l=>f l a)) (h01:∀ l a,0<=f l a/\f l a<=B):
 Integrable (fun l=>sb_dE hK l T (f l)) (sb_L E T):=by
 refine Integrable.of_bound (Finset.measurable_sum _ fun a _=>(measurable_finPathWeight _ a).mul (hm a)).aestronglyMeasurable B ?_
 filter_upwards with l;rw[norm_eq_abs,abs_of_nonneg (detExpect_nonneg _ _ _ fun a=>(h01 l a).1)];exact detExpect_le_const _ _ _ fun a=>(h01 l a).2
private lemma sb_int_sup {K T:ℕ} (hK:2<=K) (E:StochEnv K) (i:Fin K) (c:ℝ):
 Integrable (fun l=>sb_dE hK l T (sb_eM E i c l)) (sb_L E T):=
 sb_int_dE hK E (B:=exp (|c| *↑T))
  (fun a=>continuous_exp.measurable.comp ((sb_mc.mul ((Finset.measurable_sum _ fun s _=>by split_ifs;exact measurable_clamp01.comp ((measurable_pi_apply i).comp (measurable_pi_apply s));exact sb_mc).sub sb_mc)).sub sb_mc))
  (fun l a=>⟨(exp_pos _).le,exp_le_exp.mpr<|by
   have hN:(pullCount a i:ℝ)<=T:=by exact_mod_cast pullCount_le_len a i
   have ⟨h1,h2⟩:=abs_le.mp (lossSum_sub_mean_abs_le E l a i)
   rcases abs_cases c with ⟨hc,_⟩|⟨hc,_⟩ <;> nlinarith[show 0<=c^2/8*↑(pullCount a i) by positivity]⟩)
lemma expSupermart_le_one {K:ℕ} (hK:2<=K) (E:StochEnv K) (i:Fin K) (lam:ℝ) (T:ℕ):
 ∫ ℓ,detExpect (policyPi K hK) (finObliviousAdv ℓ) T
  (fun acts=>exp (lam*(lossSum ℓ acts i-E.mean i*(pullCount acts i:ℝ))-lam^2/8*(pullCount acts i:ℝ))) ∂(lossMeasure E T)<=1:=by
 let P:=policyPi K hK
 induction T with
 | zero=>
  rw[show (fun l:Fin 0->Fin K->ℝ=>sb_dE hK l 0 (sb_eM E i lam l))=fun _=>1 by ext l;dsimp[sb_dE];rw[show sb_eM E i lam l=fun _=>1 by ext a;simp[sb_eM,lossSum,pullCount,univ_eq_empty],detExpect_const],integral_lossMeasure_const]
 | succ T ih=>
  let f:=fun l:Fin (T+1)->Fin K->ℝ=>sb_dE hK l (T+1) (sb_eM E i lam l)
  let q:=fun x:Fin K->ℝ=>exp (lam*(clamp01 (x i)-E.mean i)-lam^2/8)
  have hf:=sb_int_sup (T:=T+1) hK E i lam
  change ∫ l,f l ∂(sb_L E (T+1))<=1;rw[integral_lossMeasure_succ E f hf]
  have hq:Integrable q E.ν:=by
   refine Integrable.of_bound (continuous_exp.measurable.comp ((sb_mc.mul ((measurable_clamp01.comp (measurable_pi_apply i)).sub sb_mc)).sub sb_mc)).aestronglyMeasurable (exp |lam|) ?_
   filter_upwards with x;rw[norm_eq_abs,abs_of_pos (exp_pos _)];refine exp_le_exp.mpr ?_
   have ⟨h1,h2⟩:=clamp01_mem (x i);have ⟨m1,m2⟩:=E.mean_mem_Icc i;rcases abs_cases lam with ⟨h,_⟩|⟨h,_⟩ <;> nlinarith
  have hm:∫ x,q x ∂E.ν<=1:=by
   rw[show q=fun x=>exp (-(lam^2/8))*exp (lam*(clamp01 (x i)-E.mean i)) by ext x;dsimp[q];rw[<-exp_add];congr 1;ring,integral_const_mul]
   exact (sb_ml (stochEnv_mgf_le E i lam) (exp_pos _).le).trans_eq (by rw[<-exp_add];simp)
  have hi (u:Fin T->Fin K->ℝ):∫ x,f (Fin.snoc u x) ∂E.ν<=sb_dE hK u T (sb_eM E i lam u):=by
   have hs x:f (Fin.snoc u x)=∑ p,pathWeight P (finObliviousAdv u) p*sb_eM E i lam u p*∑ j,P.prob T (sb_oH u p) j*if j=i then q x else 1:=by
    have h0:prefixLoss (Fin.snoc u x) (Nat.le_succ T)=u:=by ext s k;simp[prefixLoss,Fin.snoc,s.2]
    dsimp[f,sb_dE];rw[detExpect_succ];dsimp[detExpect];refine sum_congr rfl fun p _=>?_
    rw[pathWeight_finObliviousAdv_prefix P _ (Nat.le_succ T) p,obsHistory_finObliviousAdv_prefix _ (Nat.le_succ T) p,h0,mul_assoc]
    congr 1;rw[mul_sum];refine sum_congr rfl fun j _=>?_
    dsimp[sb_eM,q];rw[sb_psnoc,show lossSum (Fin.snoc u x) (Fin.snoc p j) i=lossSum u p i+if j=i then clamp01 (x i) else 0 by unfold lossSum;rw[Fin.sum_univ_castSucc];simp[Fin.snoc_castSucc,Fin.snoc_last]]
    by_cases h:j=i
    . simp only[if_pos h];rw[mul_left_comm,<-exp_add];congr 2;ring
    . simp[h];ring
   simp_rw[hs]
   have hj p j:Integrable (fun x=>P.prob T (sb_oH u p) j*if j=i then q x else 1) E.ν:=by by_cases h:j=i <;> simp only[h,ite_true,ite_false];exact hq.const_mul _;exact (sb_ic 1).const_mul _
   rw[sb_is _ fun p _=>(sb_if _ fun j _=>hj p j).const_mul _];refine sum_le_sum fun p _=>?_
   rw[integral_const_mul,sb_is _ fun j _=>hj p j]
   exact mul_le_of_le_one_right (mul_nonneg (pathWeight_nonneg P _ p) (exp_pos _).le) ((sum_le_sum fun j _=>by rw[integral_const_mul];split_ifs;exact mul_le_of_le_one_right (P.prob_nonneg _ _ _) hm;simp).trans_eq (P.prob_sum_one _ _))
  exact (integral_mono (by
   let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (T+1)=>Fin K->ℝ) (Fin.last T)
   have h1:=((measurePreserving_piFinSuccAbove (fun _:Fin (T+1)=>E.ν) (Fin.last T)).symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
   rw[<-show (fun p:(Fin K->ℝ)×(Fin T->Fin K->ℝ)=>f (Fin.snoc p.2 p.1))=f∘e.symm by ext p;congr 1;ext s;dsimp[e];symm;refine Fin.lastCases (by simp[Fin.snoc_last]) (fun j=>by simp[Fin.snoc_castSucc]) s] at h1
   exact h1.integral_prod_right) (sb_int_sup hK E i lam) hi).trans ih
def Mprev (K k:ℕ):ℝ:=(1/(K:ℝ))*∑ t∈range (Tepoch (k-1)),epsSeq (t+1)
def goodMeanPred {K:ℕ} (hK:2<=K) (E:StochEnv K) (k:ℕ)
 (ℓ:Fin (Tepoch (k-1))->Fin K->ℝ) (acts:Fin (Tepoch (k-1))->Fin K):Prop:=
 let st:=runState hK (Tepoch (k-1)) (obsHistory (finObliviousAdv ℓ) acts)
 ∀ i:Fin K,|empMean st.N st.S i-E.mean i|<=confRadius K k st.N i
def goodPullPred (K k:ℕ) (acts:Fin (Tepoch (k-1))->Fin K):Prop:=∀ i:Fin K,(1/2)*Mprev K k<=(pullCount acts i:ℝ)
def goodEventPred {K:ℕ} (hK:2<=K) (E:StochEnv K) (k:ℕ)
 (ℓ:Fin (Tepoch (k-1))->Fin K->ℝ) (acts:Fin (Tepoch (k-1))->Fin K):Prop:=goodMeanPred hK E k ℓ acts/\goodPullPred K k acts
def badMeanInd {K:ℕ} (hK:2<=K) (E:StochEnv K) (k:ℕ)
 (ℓ:Fin (Tepoch (k-1))->Fin K->ℝ) (acts:Fin (Tepoch (k-1))->Fin K):ℝ:=if goodMeanPred hK E k ℓ acts then 0 else 1
def badPullInd (K k:ℕ) (acts:Fin (Tepoch (k-1))->Fin K):ℝ:=if goodPullPred K k acts then 0 else 1
def badEventInd {K:ℕ} (hK:2<=K) (E:StochEnv K) (k:ℕ)
 (ℓ:Fin (Tepoch (k-1))->Fin K->ℝ) (acts:Fin (Tepoch (k-1))->Fin K):ℝ:=if goodEventPred hK E k ℓ acts then 0 else 1
lemma measurable_badMeanInd {K:ℕ} (hK:2<=K) (E:StochEnv K) (k:ℕ) (acts:Fin (Tepoch (k-1))->Fin K):
 Measurable (fun ℓ:Fin (Tepoch (k-1))->Fin K->ℝ=>badMeanInd hK E k ℓ acts):=by
 let T:=Tepoch (k-1);unfold badMeanInd;refine Measurable.ite ?_ sb_mc sb_mc
 rw[show {l:Fin T->Fin K->ℝ|goodMeanPred hK E k l acts}=⋂ i,(fun l:Fin T->Fin K->ℝ=>
  |empMean (pullCount acts) (sb_rS hK T (sb_oH l acts)).S i-E.mean i|) ⁻¹' Set.Iic (confRadius K k (pullCount acts) i) by ext l;simp[goodMeanPred,sb_rS,sb_oH,T,funext (runState_N_obsHistory hK l acts)]]
 refine MeasurableSet.iInter fun i=>(Measurable.abs (Measurable.sub ?_ sb_mc)) measurableSet_Iic
 unfold empMean;split_ifs;exact (((measurable_runState_fields hK T).2.2.2.1 i).comp (measurable_finObsHistory (T:=T) acts)).div sb_mc;exact sb_mc
lemma sum_inv_sq_lt_two (N:ℕ):∑ n∈Icc 1 N,(1/((n:ℝ)^2))<2:=by
 cases N with
 | zero=>simp
 | succ N=>
  suffices h:∀ k:ℕ,1<=k->∑ n∈Icc 1 k,(1/((n:ℝ)^2))<=(2:ℝ)-1/↑k by linarith[h (N+1) (by omega),show (0:ℝ)<1/↑(N+1) by positivity]
  intro k hk;induction k with
  | zero=>omega
  | succ k ih=>
   rcases eq_or_lt_of_le hk with he|hlt
   . rw[<-he];norm_num
   . rw[sb_Icc (by omega),sum_insert (by simp)]
     have h0:(0:ℝ)<k:=by norm_cast;omega
     have:1/((k+1:ℕ):ℝ)^2<=1/(k:ℝ)-1/↑(k+1):=by rw[show 1/(k:ℝ)-1/↑(k+1)=1/(↑k*↑(k+1)) by push_cast;rw[div_sub_div _ _ h0.ne' (by positivity)];ring];exact sb_od (by positivity) (by push_cast;nlinarith)
     linarith[ih (by omega)]
lemma lemma9_badMean_prob {K:ℕ} (hK:2<=K) (E:StochEnv K) {k:ℕ} (hk:mStar K hK<=k):
 ∫ ℓ,detExpect (policyPi K hK) (finObliviousAdv ℓ) (Tepoch (k-1)) (badMeanInd hK E k ℓ) ∂(lossMeasure E (Tepoch (k-1)))<(2:ℝ)⁻¹^k:=by
 set T:=Tepoch (k-1);let L:=sb_L E T;have _:=hk
 let D (n:ℕ):ℝ:=4*↑K*(2:ℝ)^k*↑n^2;let r n:=sqrt (log (D n)/(2*↑n))
 let U i n (l:Fin T->Fin K->ℝ):=sb_eM E i (4*r n) l;let V i n (l:Fin T->Fin K->ℝ):=sb_eM E i (-(4*r n)) l
 let F i n l a:=(1/D n)*(U i n l a+V i n l a);let G i n l:=(1/D n)*(sb_dE hK l T (U i n l)+sb_dE hK l T (V i n l))
 have hK2:(2:ℝ)<=K:=by norm_cast
 have h2:(1:ℝ)<=2^k:=one_le_pow₀ one_le_two
 have hp l a:badMeanInd hK E k l a<=∑ i,∑ n∈Icc 1 T,F i n l a:=by
  have h0 i n:0<=F i n l a:=by dsimp[F,D,U,V,sb_eM];positivity
  unfold badMeanInd;split_ifs with hg
  . exact sum_nonneg fun i _=>sum_nonneg fun n _=>h0 i n
  . unfold goodMeanPred at hg;dsimp at hg;push_neg at hg;obtain ⟨i,hi⟩:=hg
    set s:=sb_rS hK T (sb_oH l a);set n:=sb_N a i
    have hN:s.N i=n:=runState_N_obsHistory hK l a i;have hS:s.S i=lossSum l a i:=runState_S_obsHistory hK l a i
    have hn1:1<=n:=by
     by_contra h0;have ⟨m1,m2⟩:=E.mean_mem_Icc i;have hN0:s.N i=0:=by omega
     have hl:|empMean s.N s.S i-E.mean i|<=1/2:=by unfold empMean;rw[if_neg (by omega),abs_le];constructor <;> linarith
     have hlg:1<=log (4*↑K*2^k):=by rw[<-log_exp 1];exact log_le_log (exp_pos 1) (by nlinarith[exp_one_bounds.2])
     unfold confRadius at hi;rw[hN0,max_eq_right (Nat.zero_le 1)] at hi;simp only[Nat.cast_one,one_pow,mul_one] at hi
     linarith[(le_sqrt (by norm_num) (by linarith)).mpr (by linarith:(1/2:ℝ)^2<=log (4*↑K*2^k)/2)]
    have hnp:(0:ℝ)<n:=by norm_cast
    have hD:1<D n:=by have:(1:ℝ)<=n:=(by norm_cast);dsimp[D];nlinarith[show (8:ℝ)<=4*↑K*2^k by nlinarith,sq_nonneg (↑n-1)]
    have hr2:2*↑n*(r n)^2=log (D n):=by dsimp[r];rw[sq_sqrt (div_nonneg (log_pos hD).le (by linarith)),mul_div_cancel₀ _ (by linarith)]
    rw[show confRadius K k s.N i=r n by unfold confRadius;dsimp[r,D];rw[hN,max_eq_left hn1],show empMean s.N s.S i=lossSum l a i/n by unfold empMean;rw[hN,if_pos hn1,hS]] at hi
    have hd:↑n*r n< |lossSum l a i-E.mean i*n|:=by rw[show lossSum l a i/(n:ℝ)-E.mean i=(lossSum l a i-E.mean i*n)/n by rw[sub_div,mul_div_cancel_right₀ _ hnp.ne'],abs_div,abs_of_pos hnp,lt_div_iff₀ hnp] at hi;linarith
    exact (by
     have hDp:0<D n:=by linarith
     dsimp[F];rw[one_div_mul_eq_div,le_div_iff₀ hDp,one_mul,<-exp_log hDp]
     rcases lt_abs.mp hd with h|h
     . exact (exp_le_exp.mpr (by nlinarith[sqrt_nonneg (log (D n)/(2*↑n))])).trans (le_add_of_nonneg_right (exp_pos _).le)
     . exact (exp_le_exp.mpr (by nlinarith[sqrt_nonneg (log (D n)/(2*↑n))])).trans (le_add_of_nonneg_left (exp_pos _).le):1<=F i n l a).trans ((single_le_sum (fun m _=>h0 i m) (mem_Icc.mpr ⟨hn1,pullCount_le_len a i⟩)).trans (single_le_sum (fun j _=>sum_nonneg fun m _=>h0 j m) (mem_univ i)))
 have hg i n:Integrable (G i n) L:=((sb_int_sup hK E i _).add (sb_int_sup hK E i _)).const_mul _
 have hl:∫ l,sb_dE hK l T (badMeanInd hK E k l) ∂L<=∑ _i:Fin K,∑ n∈Icc 1 T,(1/D n)*2:=by
  refine ((integral_mono (sb_int_dE hK E (measurable_badMeanInd hK E k) (fun _ _=>sb_ind _)) (sb_if _ fun i _=>sb_if _ fun n _=>hg i n) fun l=>(sb_dM _ _ T (hp l)).trans_eq<|by rw[detExpect_sum];refine sum_congr rfl fun i _=>?_;rw[detExpect_sum];exact sum_congr rfl fun n _=>by dsimp[F,G];rw[detExpect_smul,detExpect_add]).trans_eq (sb_is _ fun i _=>sb_if _ fun n _=>hg i n)).trans (sum_le_sum fun i _=>?_)
  rw[sb_is _ fun n _=>hg i n];refine sum_le_sum fun n _=>?_
  dsimp[G];rw[integral_const_mul,integral_add (sb_int_sup hK E i _) (sb_int_sup hK E i _)];gcongr;linarith[expSupermart_le_one hK E i (4*r n) T,expSupermart_le_one hK E i (-(4*r n)) T]
 have hs:∑ _i:Fin K,∑ n∈Icc 1 T,(1/D n)*2=((2:ℝ)⁻¹^k/2)*∑ n∈Icc 1 T,(1/((n:ℝ)^2)):=by
  simp[mul_sum];refine sum_congr rfl fun n hn=>?_
  have:(0:ℝ)<n:=by have:=(mem_Icc.mp hn).1;norm_cast
  dsimp[D];simp only[<-one_div];rw[show (K:ℝ)*(1/(4*↑K*2^k*↑n^2)*2)=2*↑K/(4*↑K*2^k*↑n^2) by ring,show 1/(2:ℝ)^k/2*(1/↑n^2)=1/(2*2^k*↑n^2) by ring,div_eq_div_iff (by positivity) (by positivity)];ring
 exact hl.trans_lt (by rw[hs];nlinarith[sum_inv_sq_lt_two T,show (0:ℝ)<(2:ℝ)⁻¹^k/2 by positivity])
lemma pullCount_mgf_le {K:ℕ} (hK:2<=K) (adv:DetAdversary K) (i:Fin K) (T:ℕ):
 detExpect (policyPi K hK) adv T (fun acts=>exp (-(log 2)*(pullCount acts i:ℝ)))<=exp (-(1/(2*(K:ℝ)))*∑ t∈range T,epsSeq (t+1)):=by
 let P:=policyPi K hK;let e:∀ {n},(Fin n->Fin K)->ℝ:=fun a=>exp (-(log 2)*↑(sb_N a i))
 induction T with
 | zero=>rw[show (fun a:Fin 0->Fin K=>e a)=fun _=>1 by ext a;simp[e,sb_N,pullCount],detExpect_const];simp
 | succ T ih=>
  rw[detExpect_succ,sum_range_succ,mul_add,exp_add];set c:=exp (-(1/(2*↑K))*epsSeq (T+1));let o:=obsHistory adv (t:=T)
  have hs (p:Fin T->Fin K):∑ j,P.prob T (o p) j*e (Fin.snoc p j)<=e p*c:=by
   have h1 j:P.prob T (o p) j*e (Fin.snoc p j)=e p*(P.prob T (o p) j-if j=i then (1/2)*P.prob T (o p) i else 0):=by
    dsimp[e];rw[sb_psnoc];by_cases h:j=i
    . subst h;rw[if_pos rfl,if_pos rfl,mul_add,mul_one,exp_add,exp_neg,exp_log zero_lt_two];ring
    . rw[if_neg h,if_neg h,add_zero];ring
   simp_rw[h1,<-mul_sum,sum_sub_distrib,P.prob_sum_one,sum_ite_eq',mem_univ,if_true];refine sb_ml ?_ (exp_pos _).le
   have hp:epsSeq (T+1)/↑K<=P.prob T (o p) i:=by
    dsimp[P,policyPi,activePtilde,mixDist];have hv:=sb_rV hK T (o p)
    exact le_add_of_nonneg_left (mul_nonneg (by linarith[epsSeq_le_quarter (T+1)]) (ftrlDist_nonneg hK _ (lt_of_lt_of_le (by norm_num) (activeBeta_ge_six (t:=T) hv.U_ge)) (sb_aV hK hv).2.2.2.1 i))
   exact (by linarith[show (1/(2*(K:ℝ)))*epsSeq (T+1)=(1/2)*(epsSeq (T+1)/↑K) by ring]:1-1/2*P.prob T (o p) i<=-(1/(2*↑K))*epsSeq (T+1)+1).trans (add_one_le_exp _)
  exact ((sb_dM P adv T hs).trans_eq (by rw[show (fun p=>e p*c)=fun p=>c*e p by ext p;ring,detExpect_smul])).trans (by rw[mul_comm];gcongr)
lemma lemma9_badPull_det {K:ℕ} (hK:2<=K) (adv:DetAdversary K) (k:ℕ):
 detExpect (policyPi K hK) adv (Tepoch (k-1)) (badPullInd K k)<=(K:ℝ)*exp (-0.15*Mprev K k):=by
 let P:=policyPi K hK;set T:=Tepoch (k-1);set M:=Mprev K k;let c:=exp (log 2/2*M)
 have hM:0<=M:=mul_nonneg (by positivity) (sum_nonneg fun t _=>epsSeq_nonneg (by omega))
 have hp (a:Fin T->Fin K):badPullInd K k a<=∑ i,c*exp (-(log 2)*↑(sb_N a i)):=by
  unfold badPullInd;split_ifs with hg
  . exact sum_nonneg fun _ _=>by positivity
  . unfold goodPullPred at hg;push_neg at hg;obtain ⟨i,hi⟩:=hg
    exact (by dsimp[c];rw[<-exp_add];exact one_le_exp (by nlinarith[log_two_gt]):1<=c*exp (-(log 2)*↑(sb_N a i))).trans (single_le_sum (f:=fun j=>c*exp (-(log 2)*↑(sb_N a j))) (fun _ _=>by positivity) (mem_univ i))
 refine (sb_dM P adv T hp).trans ?_;rw[detExpect_sum];simp_rw[detExpect_smul]
 refine (sum_le_sum (g:=fun _=>exp (-0.15*M)) fun i _=>?_).trans_eq (by simp)
 have hm:=pullCount_mgf_le hK adv i T
 rw[show -(1/(2*(K:ℝ)))*∑ t∈range T,epsSeq (t+1)=-(1/2)*M by dsimp[M];unfold Mprev;ring] at hm
 exact (sb_ml hm (exp_pos _).le).trans<|by dsimp[c];rw[<-exp_add];exact exp_le_exp.mpr (by nlinarith[log_two_lt])
lemma Mprev_lower {K k:ℕ} (hK:2<=K) (hk:6<=k):
 (sqrt (log 2)/(2*(K:ℝ)))*(2:ℝ)^((k-1:ℝ)/2)<=Mprev K k:=by
 have hT:256<=Tepoch (k-1):=by have:=Tepoch_mono (by omega:5<=k-1);rw[Tepoch_pos (by omega)] at this;omega
 have hs:sqrt (log (Tepoch (k-1):ℝ))=sqrt (log 2)*(2:ℝ)^((k-1:ℝ)/2):=by
  rw[Tepoch_pos (by omega),Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_pow,Nat.cast_ofNat,sqrt_mul (by positivity),mul_comm]
  congr 1;rw[sqrt_eq_rpow,<-rpow_natCast (2:ℝ) (k-1),<-rpow_mul (by norm_num)];congr 1;rw[Nat.cast_sub (by omega),Nat.cast_one];ring
 unfold Mprev;have h1:=sb_ml (lemma6_eps_sum_lower (Tepoch (k-1)) hT) (by positivity:0<=1/(K:ℝ));rw[hs] at h1
 exact (by ring:_=1/(K:ℝ)*(1/2*(sqrt (log 2)*(2:ℝ)^((k-1:ℝ)/2)))).trans_le h1
def rhoSeq (K k:ℕ):ℝ:=sqrt (log ((K:ℝ)*(2:ℝ)^k*(Mprev K k)^2)/Mprev K k)
lemma cube_le_exp_div {a x:ℝ} (ha:0<a) (hx:0<=x):x^3<=6/a^3*exp (a*x):=by
 have h0:=sum_le_exp_of_nonneg (mul_nonneg ha.le hx) 4;simp only[sum_range_succ,range_zero,sum_empty,Nat.factorial] at h0
 have h1:(a^3/6)*x^3<=exp (a*x):=by nlinarith[show (a*x)^3/6=a^3/6*x^3 by ring,show 0<=(a*x)^2/2 by positivity,mul_nonneg ha.le hx]
 linarith[sb_ml h1 (by positivity:0<=6/a^3),show 6/a^3*(a^3/6*x^3)=x^3 by rw[<-mul_assoc,div_mul_div_cancel₀ (by positivity)];ring]
private lemma sb_Mprev_poly {K:ℕ} (hK:2<=K) (C:ℝ):∃ k0:ℕ,∀ k ≥ k0,10<=k/\C*↑k^4<=Mprev K k:=by
 set D:=sqrt (log 2)/(2*↑K)*(0.17^3/6)^2
 have hD:0<D:=mul_pos (div_pos (sqrt_pos.mpr (by linarith[log_two_gt])) (by positivity)) (by positivity)
 obtain ⟨k1,hk1⟩:=exists_nat_gt (64*max C 1/D+10)
 refine ⟨max k1 10,fun k hk=>⟨by omega,?_⟩⟩
 have hkr:(10:ℝ)<=k:=by norm_cast;omega
 have h1r:64*max C 1/D+10<k:=hk1.trans_le (by norm_cast;omega)
 set x:ℝ:=↑k-1
 have h1:0.17^3/6*x^3<=exp (0.17*x):=by linarith[sb_ml (cube_le_exp_div (a:=0.17) (x:=x) (by norm_num) (by linarith)) (by norm_num:(0:ℝ)<=0.17^3/6)]
 have hs:=sb_pl (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3)) h1 2
 rw[<-exp_nat_mul,show (2:ℕ)*(0.17*x)=0.34*x by push_cast;ring] at hs
 have he:exp (0.34*x)<=(2:ℝ)^(x/2):=by rw[rpow_def_of_pos zero_lt_two];exact exp_le_exp.mpr (by nlinarith[log_two_gt])
 have h6:D*x^6<=Mprev K k:=(by dsimp[D];ring:_=_).trans_le ((sb_ml (hs.trans he) (div_nonneg (sqrt_nonneg _) (by positivity))).trans (Mprev_lower hK (by omega)))
 have hD2:64*C<=D*↑k^2:=by linarith[(div_lt_iff₀ hD).mp (by nlinarith:64*max C 1/D<↑k^2),le_max_left C 1]
 exact (by nlinarith[show (0:ℝ)<=↑k^4 by positivity]:C*↑k^4<=D*(↑k/2)^6).trans ((sb_ml (sb_pl (by linarith) (by linarith:(k:ℝ)/2<=x) 6) hD.le).trans h6)
lemma lemma9_bad_prob_decay {K:ℕ} (hK:2<=K) (ε:ℝ) (hε:0<ε):
 ∃ k0:ℕ,mStar K hK<=k0/\∀ k ≥ k0,(log (log ((Tepoch k:ℝ)+100)))^2*((2:ℝ)⁻¹^k+(K:ℝ)*exp (-0.15*Mprev K k))<=ε/\2<=Mprev K k:=by
 obtain ⟨kA,hkA⟩:=exists_nat_gt ((1+↑K)*(6/log 2^3)/ε);obtain ⟨kB,hkB⟩:=sb_Mprev_poly hK 10
 refine ⟨max (mStar K hK) (max kA kB),le_max_left _ _,fun k hk=>?_⟩
 obtain ⟨h10,hM4⟩:=hkB k (by omega);have hkr:(10:ℝ)<=k:=by norm_cast
 have hA:(1+↑K)*(6/log 2^3)/ε<k:=hkA.trans_le (by norm_cast;omega)
 set x:ℝ:=↑k;set t:ℝ:=↑(Tepoch k)+100
 have hM:10*x<=Mprev K k:=by nlinarith[sq_nonneg (x-1),sq_nonneg (x^2-1)]
 refine ⟨?_,by linarith⟩
 have hl:log (log t)<=x:=by
  have h7:7<=2^k:=by have:=Nat.pow_le_pow_right (by omega:1<=2) (by omega:3<=k);omega
  have h1:t<=2^(2^k+1):=by dsimp[t];rw[Tepoch_pos (by omega),pow_succ,Nat.cast_pow,Nat.cast_ofNat];linarith[(by norm_num:(100:ℝ)<=2^7).trans (sb_pr one_le_two h7:(2:ℝ)^7<=2^(2^k))]
  have hl1:=log_le_log (by positivity) h1;rw[log_pow] at hl1;push_cast at hl1
  have h2k:(4:ℝ)<=2^k:=(by norm_num:(4:ℝ)=2^2).trans_le (sb_pr one_le_two (by omega))
  exact (log_le_log (log_pos (by dsimp[t];linarith[sb_nn (α:=ℝ) (Tepoch k)])) (by nlinarith[log_two_lt]:log t<=2^k)).trans (by rw[log_pow];nlinarith[log_two_lt])
 have hl0:0<=log (log t):=by linarith[log_log_add100_gt_one ((by rw[Tepoch_pos (by omega)];exact_mod_cast Nat.one_le_two_pow):(1:ℝ)<=Tepoch k)]
 have he2:exp (-0.15*Mprev K k)<=(2:ℝ)⁻¹^k:=by rw[show (2:ℝ)⁻¹^k=exp (-(x*log 2)) by rw[inv_pow,exp_neg,exp_nat_mul,exp_log zero_lt_two]];exact exp_le_exp.mpr (by nlinarith[log_two_lt])
 have hk2:x^2*(2:ℝ)⁻¹^k<=(6/log 2^3)/x:=by
  have hc:=cube_le_exp_div (a:=log 2) (x:=x) (by linarith[log_two_gt]) (by linarith)
  rw[show exp (log 2*x)=2^k by rw[mul_comm,exp_nat_mul,exp_log zero_lt_two]] at hc
  rw[inv_pow,<-div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by linarith)];linarith[show x^2*x=x^3 by ring]
 refine (mul_le_mul (sb_pl hl0 hl 2) (by nlinarith[sb_nn (α:=ℝ) K]:_<=(1+↑K)*(2:ℝ)⁻¹^k) (by positivity) (sq_nonneg _)).trans ?_
 rw[show x^2*((1+↑K)*(2:ℝ)⁻¹^k)=(1+↑K)*(x^2*(2:ℝ)⁻¹^k) by ring]
 exact (sb_ml hk2 (by positivity)).trans (by rw[<-mul_div_assoc,div_le_iff₀ (by linarith)];linarith[(div_lt_iff₀ hε).mp hA])
lemma lemma9_rho_decay {K:ℕ} (hK:2<=K) (ε:ℝ) (hε:0<ε):
 ∃ k0:ℕ,mStar K hK<=k0/\∀ k ≥ k0,2<=Mprev K k/\rhoSeq K k<=ε/\rhoSeq K k*cCap K hK k<=ε:=by
 set C:=max 4 (max (4/ε^2) (64/ε^4));obtain ⟨k1,hk1⟩:=sb_Mprev_poly hK C
 refine ⟨max (mStar K hK) (max K k1),le_max_left _ _,fun k hk=>?_⟩
 obtain ⟨h10,hMC⟩:=hk1 k (by omega);have hkr:(10:ℝ)<=k:=by norm_cast
 have hKk:(K:ℝ)<=k:=by norm_cast;omega
 set x:ℝ:=↑k;set M:=Mprev K k;set A:ℝ:=↑K*2^k*M^2
 have hKp:(0:ℝ)<K:=by norm_cast;omega
 have hM4:4<=M:=by nlinarith[le_max_left 4 (max (4/ε^2) (64/ε^4)),one_le_pow₀ (by linarith:1<=x) (n:=4)]
 have hMp:0<M:=by linarith
 have hn:log A<=2*x+4*sqrt M:=by
  dsimp[A];rw[log_mul (by positivity) (by positivity),log_mul hKp.ne' (by positivity),log_pow,log_pow];push_cast
  have:=log_le_sub_one_of_pos (sqrt_pos.mpr hMp);rw[log_sqrt hMp.le] at this;nlinarith[log_le_sub_one_of_pos hKp,log_two_lt]
 have hsq:x^2*(log A/M)<=ε^2:=by
  rw[<-mul_div_assoc,div_le_iff₀ hMp]
  have h1:4*x^3<=M*ε^2:=(div_le_iff₀ (by positivity)).mp (by rw[<-div_mul_eq_mul_div];exact (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) (by nlinarith[show 0<=x^3 by positivity]:x^3<=x^4) (by positivity) (by positivity)).trans hMC)
  have h2:64*x^4<=M*ε^4:=(div_le_iff₀ (by positivity)).mp (by rw[<-div_mul_eq_mul_div];nlinarith[le_max_right (4/ε^2) (64/ε^4),le_max_right 4 (max (4/ε^2) (64/ε^4)),show 0<=x^4 by positivity])
  have h3:8*x^2<=sqrt M*ε^2:=le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by nlinarith[mul_self_sqrt hMp.le])
  nlinarith[sq_nonneg x,mul_self_sqrt hMp.le,sqrt_nonneg M]
 have hr0:0<=rhoSeq K k:=sqrt_nonneg _
 have hrk:rhoSeq K k*x<=ε:=by
  have hlog:0<=log A:=log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_cast;omega) (one_le_pow₀ one_le_two)) (by nlinarith))
  have h1:=sqrt_le_sqrt ((show (rhoSeq K k*x)^2=x^2*(log A/M) by unfold rhoSeq;rw[mul_pow,sq_sqrt (div_nonneg hlog hMp.le)];ring).le.trans hsq)
  rwa[sqrt_sq (mul_nonneg hr0 (by linarith)),sqrt_sq hε.le] at h1
 exact ⟨by linarith,(by nlinarith:rhoSeq K k<=rhoSeq K k*x).trans hrk,(sb_ml (cCap_le_nat hK k) hr0).trans hrk⟩
private lemma sb_mvt {f f':ℝ->ℝ} {x1 x2:ℝ} (h12:x1<=x2)
 (hd:∀ x∈Set.Icc x1 x2,HasDerivAt f (f' x) x) (hnp:∀ x∈Set.Ioo x1 x2,f' x<=0):f x2<=f x1:=by
 rcases eq_or_lt_of_le h12 with rfl|hlt
 . exact le_rfl
 . obtain ⟨c,hc,hs⟩:=exists_hasDerivAt_eq_slope f f' hlt (fun x hx=>(hd x hx).continuousAt.continuousWithinAt) (fun x hx=>hd x ⟨hx.1.le,hx.2.le⟩)
   have h:=mul_nonpos_of_nonpos_of_nonneg (hnp c hc) (sub_nonneg.mpr hlt.le);rw[hs,div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at h;linarith
lemma confRadius_le_rhoSeq {K k:ℕ} (hK:2<=K) (hk:6<=k) (hM2:2<=Mprev K k)
 {N:Fin K->ℕ} {i:Fin K} (hNi:(1/2)*Mprev K k<=(N i:ℝ)):confRadius K k N i<=rhoSeq K k:=by
 unfold confRadius rhoSeq;refine sqrt_le_sqrt ?_
 have hN1:1<=N i:=by exact_mod_cast (by linarith:(1:ℝ)<=N i)
 rw[max_eq_left hN1];set A:ℝ:=4*↑K*2^k
 have hA:exp 2<A:=by
  have he2:exp 2<8:=by rw[show exp 2=exp 1^2 by rw[<-exp_nat_mul];norm_num];exact (pow_lt_pow_left₀ exp_one_bounds.2 (exp_pos 1).le (by norm_num)).trans (by norm_num)
  have:(2:ℝ)<=K:=by norm_cast
  have:(64:ℝ)<=2^k:=(by norm_num:(64:ℝ)=2^6).trans_le (sb_pr one_le_two hk)
  dsimp[A];nlinarith
 have hAp:0<A:=(exp_pos 2).trans hA
 refine (sb_mvt hNi (f:=fun x=>log (A*x^2)/(2*x)) (f':=fun x=>(2-log (A*x^2))/(2*x^2))
  (fun x hx=>by
   have hxp:0<x:=by linarith[hx.1]
   have h1:HasDerivAt (fun y:ℝ=>A*y^2) (2*A*x) x:=by convert (hasDerivAt_pow 2 x).const_mul A using 1;ring
   have h2:HasDerivAt (fun y:ℝ=>log (A*y^2)) (2/x) x:=by convert (hasDerivAt_log (mul_pos hAp (sq_pos_of_pos hxp)).ne').comp x h1 using 1;rw[inv_mul_eq_div,div_eq_div_iff hxp.ne' (by positivity)];ring
   convert h2.div (by simpa using (hasDerivAt_id x).const_mul (2:ℝ)) (by linarith) using 1
   rw[show 2/x*(2*x)=4 by rw[div_mul_eq_mul_div,<-mul_assoc,mul_div_cancel_right₀ _ hxp.ne'];norm_num,div_eq_div_iff (by positivity) (by positivity)];ring)
  (fun c hc=>div_nonpos_of_nonpos_of_nonneg (by linarith[log_lt_log (exp_pos 2) (by nlinarith[hc.1,sq_nonneg (c-1)]:exp 2<A*c^2),log_exp 2]) (by positivity))).trans_eq (by dsimp[A];rw[show 4*↑K*(2:ℝ)^k*(1/2*Mprev K k)^2=↑K*2^k*Mprev K k^2 by ring,show 2*(1/2*Mprev K k)=Mprev K k by ring])
lemma deltaBar_ge_gap_of_goodMean {K:ℕ} (hK:2<=K) (E:StochEnv K) (k:ℕ)
 (iStar i:Fin K) {N:Fin K->ℕ} {S:Fin K->ℝ}
 (hG:∀ j:Fin K,|empMean N S j-E.mean j|<=confRadius K k N j):E.gap iStar i<=deltaBar hK k N S i:=by
 have hi:=abs_le.mp (hG i);have hs:=abs_le.mp (hG iStar)
 exact ((by unfold StochEnv.gap;linarith[hi.1,hs.2]:E.gap iStar i<=_).trans (le_max_right 0 _)).trans (le_sup' (fun j=>max 0 ((empMean N S i+confRadius K k N i)-(empMean N S j-confRadius K k N j))) (mem_univ iStar))
lemma deltaBar_le_gap_add_four_rho {K:ℕ} (hK:2<=K) (E:StochEnv K) (k:ℕ)
 {iStar:Fin K} (hbest:HasUniqueBestArm E iStar) (i:Fin K) {N:Fin K->ℕ} {S:Fin K->ℝ}
 (hG:∀ j:Fin K,|empMean N S j-E.mean j|<=confRadius K k N j)
 {ρ:ℝ} (hρ_nn:0<=ρ) (hr:∀ j:Fin K,confRadius K k N j<=ρ):deltaBar hK k N S i<=E.gap iStar i+4*ρ:=by
 unfold deltaBar;rw[sup'_le_iff];intro j _
 refine max_le (add_nonneg (E.gap_nonneg_of_uniqueBest hbest i) (by linarith)) ?_
 have hi:=abs_le.mp (hG i);have hj:=abs_le.mp (hG j);have hμ:=E.gap_nonneg_of_uniqueBest hbest j;unfold StochEnv.gap at hμ ⊢;linarith[hi.2,hj.1,hr i,hr j]
lemma fin_geom_weighted_sum (M m:ℕ) (hM:1<=M) (hMm:M<=m):
 ∑ k∈Icc M m,(k:ℝ)*(2:ℝ)⁻¹^k=((M:ℝ)+1)*(2:ℝ)^(1-(M:ℤ))-((m:ℝ)+2)*(2:ℝ)^(-(m:ℤ)):=by
 induction m with
 | zero=>omega
 | succ m ih=>
  have h2:(2:ℝ)⁻¹^(m+1)=(2:ℝ)^(-((m+1:ℕ):ℤ)):=by rw[inv_pow,<-zpow_natCast,<-zpow_neg]
  have hz (n:ℤ):(2:ℝ)^(1+n)=2*(2:ℝ)^n:=by rw[zpow_add₀ (by norm_num),zpow_one]
  rcases eq_or_lt_of_le hMm with rfl|hlt
  · rw[Icc_self,sum_singleton,h2,show (1:ℤ)-((m+1:ℕ):ℤ)=1+-((m+1:ℕ):ℤ) by ring,hz];ring
  · rw[sb_Icc (by omega),sum_insert (by simp only[mem_Icc];omega),ih (Nat.lt_succ_iff.mp hlt),h2,show -(m:ℤ)=1+-((m+1:ℕ):ℤ) by push_cast;ring,hz];push_cast;ring
lemma fin_geom_weighted_sum_le (M m:ℕ) (hM:1<=M):
 ∑ k∈Icc M m,(k:ℝ)*(2:ℝ)⁻¹^k<=((M:ℝ)+1)*(2:ℝ)^(1-(M:ℝ)):=by
 by_cases hMm:M<=m
 · rw[fin_geom_weighted_sum M m hM hMm,show (2:ℝ)^(1-(M:ℤ))=(2:ℝ)^(1-(M:ℝ)) by rw[<-rpow_intCast];push_cast;rfl]
   linarith[show (0:ℝ)<=(↑m+2)*(2:ℝ)^(-(m:ℤ)) by positivity]
 · rw[Icc_eq_empty hMm,sum_empty];positivity
lemma weighted_two_pow_anti {x1 x2:ℝ} (hx1:2<=x1) (h12:x1<=x2):
 (x2+1)*(2:ℝ)^(1-x2)<=(x1+1)*(2:ℝ)^(1-x1):=
 sb_mvt h12 (f:=fun x=>(x+1)*(2:ℝ)^(1-x)) (f':=fun x=>(2:ℝ)^(1-x)*(1-(x+1)*log 2))
  (fun x _=>by
   have h2:HasDerivAt (fun y:ℝ=>(1-y)*log 2) (-log 2) x:=by convert ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).mul_const (log 2) using 1;ring
   have h3:HasDerivAt (fun y:ℝ=>(2:ℝ)^(1-y)) ((2:ℝ)^(1-x)*(-log 2)) x:=by
    rw[show (fun y:ℝ=>(2:ℝ)^(1-y))=fun y=>exp ((1-y)*log 2) by ext y;rw[rpow_def_of_pos zero_lt_two,mul_comm]]
    convert (hasDerivAt_exp _).comp x h2 using 1;rw[rpow_def_of_pos zero_lt_two,mul_comm (log 2)]
   convert (by simpa using (hasDerivAt_id x).add_const (1:ℝ):HasDerivAt (fun y:ℝ=>y+1) 1 x).mul h3 using 1;ring)
  (fun c hc=>mul_nonpos_of_nonneg_of_nonpos (by positivity) (by have:=hx1.trans hc.1.le;nlinarith[log_two_gt]))
lemma activeGamma_const_on_epoch {K T:ℕ} (hK:2<=K) (hist:Fin T->Fin K × ℝ)
 {t1 t2:ℕ} (ht2:t2<T) (h12:t1<=t2) (heq:epochOf (t1+1)=epochOf (t2+1)):
 activeGamma hK t1 (runState hK t1 (fun s=>hist ⟨s.1,Nat.lt_of_lt_of_le s.2 (le_trans h12 ht2.le)⟩)) =
 activeGamma hK t2 (runState hK t2 (fun s=>hist ⟨s.1,Nat.lt_of_lt_of_le s.2 ht2.le⟩)):=by
 induction t2 with
 | zero=>obtain rfl:t1=0:=Nat.eq_zero_of_le_zero h12;rfl
 | succ t2 ih=>
  rcases eq_or_lt_of_le h12 with rfl|hlt
  . rfl
  . have h1:epochOf (t1+1)=epochOf (t2+1):=le_antisymm (epochOf_mono (by omega)) ((epochOf_mono (by omega)).trans heq.symm.le)
    rw[ih (Nat.lt_of_succ_lt ht2) (Nat.lt_succ_iff.mp hlt) h1]
    conv_rhs=>unfold activeGamma;rw[if_neg (by rw[show epochOf (t2+1+1)=epochOf (t2+1) from heq.symm.trans h1];have:=Tepoch_pred_lt_of_pos (by omega:1<=t2+1);omega)]
    rfl
lemma lemma10_gamma_pathwise {K:ℕ} (hK:2<=K) (E:StochEnv K) {iStar i:Fin K}
 (hΔ:0<E.gap iStar i) {m1:ℕ} (hm1_ge:mStar K hK<=m1)
 (hm1_lt:∀ k,k<m1->cCap K hK k<=max 4 (1/(4*E.gap iStar i)))
 {T:ℕ} (hT:1<=T) (ℓ:Fin T->Fin K->ℝ) (acts:Fin T->Fin K):
 let m:=epochOf T
 activeGamma hK (T-1) (runState hK (T-1) (obsHistory (finObliviousAdv ℓ) (prefixActs acts (Nat.sub_le T 1)))) i<=
 max 4 (1/(4*E.gap iStar i)) +
  ∑ k∈Icc m1 m,if hk:Tepoch (k-1)<=T then cCap K hK k*badMeanInd hK E k (prefixLoss ℓ hk) (prefixActs acts hk) else 0:=by
 intro m;set B:=max 4 (1/(4*E.gap iStar i))
 let bM j (hj:Tepoch (j-1)<=T):=badMeanInd hK E j (sb_pL ℓ hj) (sb_pA acts hj)
 let tl n:=∑ j∈Icc m1 n,if hj:Tepoch (j-1)<=T then cCap K hK j*bM j hj else 0
 let sO t (ht:t<=T):=sb_rS hK t (sb_oH ℓ (sb_pA acts ht))
 let G t (ht:t<=T):=activeGamma hK t (sO t ht) i
 have h0 n:0<=tl n:=sum_nonneg fun j _=>by split_ifs;exact mul_nonneg (cCap_nonneg hK j) (sb_ind _).1;rfl
 have he k:epochOf (Tepoch k+1)=k+1:=by rw[epochOf_eq_iff (by omega) (by omega)];exact ⟨Nat.lt_succ_self _,Tepoch_strictMono (Nat.lt_succ_self k)⟩
 have hs k (hkT:Tepoch k<T) (hlt:k+1<m1):G (Tepoch k) hkT.le<=B+tl (k+1):=by
  have h:=(sb_aV hK (sb_rV hK (Tepoch k) (sb_oH ℓ (sb_pA acts hkT.le)))).2.2.2.2 i
  rw[he k] at h;linarith[hm1_lt (k+1) hlt,h0 (k+1)]
 have ha:∀ k (hkT:Tepoch k<T),G (Tepoch k) hkT.le<=B+tl (k+1):=fun k=>by
  induction k with
  | zero=>exact fun hkT=>hs 0 hkT (by have:=mStar_ge_six hK;omega)
  | succ k ih=>
   intro hkT;by_cases hlt:k+2<m1
   · exact hs (k+1) hkT hlt
   · push_neg at hlt;set s:=sO (Tepoch (k+1)) hkT.le
     have hTp:Tepoch k<Tepoch (k+1):=Tepoch_strictMono (Nat.lt_succ_self k)
     have hE:G (Tepoch (k+1)) hkT.le=max (s.gamma i) (gammaTilde hK (k+2) s.N s.S i):=by dsimp[G,s];unfold activeGamma;rw[he (k+1),show k+2-1=k+1 by omega,if_pos rfl];unfold epochUpdateGamma;rw[if_neg (by omega)]
     have hp:s.gamma i=G (Tepoch k) (hTp.trans hkT).le:=by
      have hp1:1<=Tepoch (k+1):=by rw[Tepoch_pos (by omega)];exact Nat.one_le_two_pow
      rw[congrFun (runState_gamma_eq_activeGamma_pred hK hp1 _) i]
      have hpe:epochOf (Tepoch k+1)=epochOf ((Tepoch (k+1)-1)+1):=by rw[Nat.sub_add_cancel hp1,he k,(epochOf_eq_iff hp1 (by omega)).mpr ⟨by simpa using hTp,le_rfl⟩]
      exact (congrFun (activeGamma_const_on_epoch hK (sb_oH ℓ acts) (t1:=Tepoch k) (t2:=Tepoch (k+1)-1) (by omega) (by omega) hpe) i).symm
     have hS:tl (k+2)=tl (k+1)+cCap K hK (k+2)*bM (k+2) hkT.le:=by
      dsimp[tl];rw[sb_Icc (by omega),sum_insert (by simp),add_comm];simp[dif_pos hkT.le]
     have hb:0<=cCap K hK (k+2)*bM (k+2) hkT.le:=mul_nonneg (cCap_nonneg hK _) (sb_ind _).1
     rw[hE,hp,hS];refine max_le (by linarith[ih (hTp.trans hkT)]) ?_
     by_cases hG:goodMeanPred hK E (k+2) (sb_pL ℓ hkT.le) (sb_pA acts hkT.le)
     . have hd:=deltaBar_ge_gap_of_goodMean hK E (k+2) iStar i (N:=s.N) (S:=s.S) (by dsimp[s,sO,sb_oH,sb_pA];rw[obsHistory_finObliviousAdv_prefix ℓ hkT.le];exact hG)
       have:gammaTilde hK (k+2) s.N s.S i<=B:=by unfold gammaTilde;rw[if_neg (lt_of_lt_of_le hΔ hd).ne'];exact (min_le_right _ _).trans (max_le_max le_rfl (sb_od (by linarith) (by linarith)))
       linarith[h0 (k+1)]
     . rw[show bM (k+2) hkT.le=1 by dsimp[bM];unfold badMeanInd;rw[if_neg hG],mul_one]
       linarith[(gammaTilde_bounds hK (hm1_ge.trans hlt) s.N s.S i).2,h0 (k+1),le_trans (by norm_num:(0:ℝ)<=4) (le_max_left 4 (1/(4*E.gap iStar i)))]
 have hm1:1<=m:=epochOf_pos T;have hTm:Tepoch (m-1)<T:=Tepoch_pred_lt_of_pos hT
 change G (T-1) (Nat.sub_le T 1)<=B+tl m
 rw[show G (T-1) (Nat.sub_le T 1)=G (Tepoch (m-1)) hTm.le from (congrFun (activeGamma_const_on_epoch hK (sb_oH ℓ acts) (t1:=Tepoch (m-1)) (t2:=T-1) (by omega) (by omega) (by rw[Nat.sub_add_cancel hT,he (m-1),Nat.sub_add_cancel hm1])) i).symm]
 simpa [Nat.sub_add_cancel hm1] using ha (m-1) hTm
lemma exists_m1 {K:ℕ} (hK:2<=K) (Δi:ℝ):∃ k:ℕ,mStar K hK<=k/\max 4 (1/(4*Δi))<cCap K hK k:=by
 obtain ⟨k0,hk0,heq⟩:=eventually_cCap_eq_nat hK;obtain ⟨n,hn⟩:=exists_nat_gt (max 4 (1/(4*Δi)))
 exact ⟨max k0 n,hk0.trans (le_max_left _ _),by rw[heq _ (le_max_left _ _)];exact hn.trans_le (by exact_mod_cast le_max_right k0 n)⟩
theorem lemma10_expected_gamma {K T:ℕ} (hK:2<=K) (hT:1<=T) (E:StochEnv K)
 {iStar i:Fin K} (hΔ:0<E.gap iStar i):
 let pol:=policyPi K hK
 let f:(Fin T->Fin K->ℝ)->ℝ:=fun ℓ=>
  detExpect pol (finObliviousAdv ℓ) T (fun acts=>
   activeGamma hK (T-1) (runState hK (T-1) (obsHistory (finObliviousAdv ℓ) (prefixActs acts (Nat.sub_le T 1)))) i)
 (∫ ℓ,f ℓ ∂(lossMeasure E T)<=6+1/(4*E.gap iStar i))/\
 (∀ {δ:ℝ},E.gap iStar i<=δ->δ<=1/20->
  ∫ ℓ,f ℓ ∂(lossMeasure E T)<=(1/4+(2:ℝ)^(1-1/(4*δ)))/E.gap iStar i):=by
 intro P f;set m:=epochOf T;set Δ:=E.gap iStar i;set x:=1/(4*Δ);set B:=max 4 x;let L:=sb_L E T
 let m1:=Nat.find (exists_m1 hK Δ);have hm1:=Nat.find_spec (exists_m1 hK Δ)
 have hlt:∀ k<m1,cCap K hK k<=B:=fun k hk=>by
  by_cases hkm:mStar K hK<=k
  · have:=Nat.find_min (exists_m1 hK Δ) hk;push_neg at this;exact this hkm
  · unfold cCap;rw[if_pos (by omega)];exact le_trans (by norm_num) (le_max_left _ _)
 have hf:=sb_int_dE hK E (B:=cCap K hK m)
  (fun a=>by rw[show (fun l:Fin T->Fin K->ℝ=>activeGamma hK (T-1) (sb_rS hK (T-1) (sb_oH l (sb_pA a (Nat.sub_le T 1)))) i)=fun l=>(sb_rS hK T (sb_oH l a)).gamma i by ext l;exact (congrFun (runState_gamma_eq_activeGamma_pred hK hT (sb_oH l a)) i).symm];exact ((measurable_runState_fields hK T).2.2.2.2 i).comp (measurable_finObsHistory a))
  (fun l a=>⟨(sb_aV hK (sb_rV hK (T-1) _)).2.2.2.1 i,by have h:=(sb_aV hK (sb_rV hK (T-1) (sb_oH l (sb_pA a (Nat.sub_le T 1))))).2.2.2.2 i;rwa[Nat.sub_add_cancel hT] at h⟩)
 let g k (h:Tepoch (k-1)<=T) (l:Fin T->Fin K->ℝ):=sb_dE hK l T (fun a=>badMeanInd hK E k (sb_pL l h) (sb_pA a h))
 let tm k l:=if h:Tepoch (k-1)<=T then cCap K hK k*g k h l else 0
 have hI:∀ k∈Icc m1 m,Integrable (tm k) L:=fun k _=>by
  dsimp[tm];split_ifs with hk
  . exact (sb_int_dE hK E (B:=1) (fun a=>(measurable_badMeanInd hK E k (sb_pA a hk)).comp (measurePreserving_prefixLoss_fin E hk).measurable) (fun _ _=>sb_ind _)).const_mul _
  . exact sb_ic 0
 have hM:∫ l,f l ∂L<=B+∑ k∈Icc m1 m,↑k*(2:ℝ)⁻¹^k:=by
  have h1:∫ l,f l ∂L<=B+∑ k∈Icc m1 m,∫ l,tm k l ∂L:=(integral_mono hf ((sb_ic B).add (sb_if _ hI)) fun l=>(sb_dM P _ T fun a=>lemma10_gamma_pathwise hK E hΔ hm1.1 hlt hT l a).trans_eq<|by rw[detExpect_add,detExpect_const,detExpect_sum];congr 1;exact sum_congr rfl fun k _=>by dsimp[tm,g];split_ifs;exact detExpect_smul P _ T _ _;exact detExpect_const P _ T 0).trans_eq (by simp only[Pi.add_apply];rw[integral_add (sb_ic B) (sb_if _ hI),integral_lossMeasure_const,sb_is _ hI])
  refine h1.trans (add_le_add_left (sum_le_sum fun k hk_m=>?_) B)
  dsimp[tm];split_ifs with hkT
  . rw[integral_const_mul,show (fun l=>g k hkT l)=fun l=>sb_dE hK (sb_pL l hkT) (Tepoch (k-1)) (badMeanInd hK E k (sb_pL l hkT)) by ext l;dsimp[g,sb_dE];rw[detExpect_prefix P _ hkT];exact sum_congr rfl fun a _=>by rw[pathWeight_finObliviousAdv_prefix P l hkT a]]
    dsimp[L];rw[integral_lossMeasure_prefix E hkT (fun l0=>sb_dE hK l0 (Tepoch (k-1)) (badMeanInd hK E k l0)) (Finset.measurable_sum _ fun a _=>(measurable_finPathWeight P a).mul (measurable_badMeanInd hK E k a)).aestronglyMeasurable]
    exact mul_le_mul (cCap_le_nat hK k) (lemma9_badMean_prob hK E (hm1.1.trans (mem_Icc.mp hk_m).1)).le (integral_nonneg fun _=>detExpect_nonneg P _ _ fun _=>(sb_ind _).1) (sb_nn k)
  . simp
 have hg:=fin_geom_weighted_sum_le m1 m (by have:=(mStar_ge_six hK).trans hm1.1;omega)
 constructor
 . have:(↑m1+1)*(2:ℝ)^(1-(m1:ℝ))<=2:=(weighted_two_pow_anti le_rfl (by have:=(mStar_ge_six hK).trans hm1.1;norm_cast;omega)).trans<|by rw[show (1:ℝ)-2=-1 by norm_num,rpow_neg zero_le_two,rpow_one];norm_num
   linarith[max_le (by linarith[div_pos one_pos (by linarith:0<4*Δ)]:(4:ℝ)<=4+x) (by linarith:x<=4+x)]
 . intro δ hΔδ hδ20
   have h5:5<=x:=(le_div_iff₀ (by linarith)).mpr (by linarith)
   have hgt:x<m1:=(by rw[<-max_eq_right (by linarith:4<=x)];exact hm1.2:x<cCap K hK m1).trans_le (cCap_le_nat hK m1)
   have ht:=(weighted_two_pow_anti (by linarith) hgt.le).trans (mul_le_mul (by linarith[show 1/Δ=4*x by dsimp[x];ring]:x+1<=1/Δ) (rpow_le_rpow_of_exponent_le one_le_two (by linarith[sb_od (by linarith:0<4*Δ) (by linarith:4*Δ<=4*δ)]):(2:ℝ)^(1-x)<=(2:ℝ)^(1-1/(4*δ))) (by positivity) (by positivity))
   have hB:B=x:=max_eq_right (by linarith);linarith[show x+(1/Δ)*(2:ℝ)^(1-1/(4*δ))=(1/4+(2:ℝ)^(1-1/(4*δ)))/Δ by dsimp[x];ring]
lemma measurable_badEventInd {K:ℕ} (hK:2<=K) (E:StochEnv K) (k:ℕ) (acts:Fin (Tepoch (k-1))->Fin K):
 Measurable (fun ℓ:Fin (Tepoch (k-1))->Fin K->ℝ=>badEventInd hK E k ℓ acts):=by
 by_cases hp:goodPullPred K k acts
 . rw[show (fun l=>badEventInd hK E k l acts)=fun l=>badMeanInd hK E k l acts by ext l;simp[badEventInd,badMeanInd,goodEventPred,hp]];exact measurable_badMeanInd hK E k acts
 . rw[show (fun l:Fin (Tepoch (k-1))->Fin K->ℝ=>badEventInd hK E k l acts)=fun _=>1 by ext l;simp[badEventInd,goodEventPred,hp]];exact sb_mc
lemma lemma9_badEvent_prob {K:ℕ} (hK:2<=K) (E:StochEnv K) {k:ℕ} (hk:mStar K hK<=k):
 ∫ ℓ,detExpect (policyPi K hK) (finObliviousAdv ℓ) (Tepoch (k-1)) (badEventInd hK E k ℓ) ∂(lossMeasure E (Tepoch (k-1)))<=
 (2:ℝ)⁻¹^k+(K:ℝ)*exp (-0.15*Mprev K k):=by
 set T:=Tepoch (k-1);let L:=sb_L E T
 have hp l a:badEventInd hK E k l a<=badMeanInd hK E k l a+badPullInd K k a:=by unfold badEventInd badMeanInd badPullInd goodEventPred;by_cases h1:goodMeanPred hK E k l a <;> by_cases h2:goodPullPred K k a <;> simp[h1,h2]
 have he:=sb_int_dE hK E (B:=1) (measurable_badEventInd hK E k) (fun _ _=>sb_ind _)
 have hm:=sb_int_dE hK E (B:=1) (measurable_badMeanInd hK E k) (fun _ _=>sb_ind _)
 change ∫ l,sb_dE hK l T (badEventInd hK E k l) ∂L<=_
 exact ((integral_mono he (hm.add (sb_ic _)) fun l=>((sb_dM _ _ T (hp l)).trans_eq (detExpect_add _ _ T _ _)).trans (add_le_add_left (lemma9_badPull_det hK _ k) _)).trans_eq (by simp only[Pi.add_apply];rw[integral_add hm (sb_ic _),integral_lossMeasure_const])).trans (add_le_add_right (lemma9_badMean_prob hK E hk).le _)
lemma lemma9_goodEvent_gamma_bounds {K T t k:ℕ} (hK:2<=K) (E:StochEnv K) {iStar:Fin K} (hbest:HasUniqueBestArm E iStar)
 (hk:mStar K hK<=k) (hM2:2<=Mprev K k) (h16:16*rhoSeq K k*cCap K hK k<=1) (ht:t<T) (heq_ep:epochOf (t+1)=k) (hkT:Tepoch (k-1)<=T)
 (ℓ:Fin T->Fin K->ℝ) (acts:Fin T->Fin K) (hgood:goodEventPred hK E k (prefixLoss ℓ hkT) (prefixActs acts hkT)):
 let γ:=activeGamma hK t (runState hK t (obsHistory (finObliviousAdv ℓ) (prefixActs acts ht.le)))
 γ iStar=cCap K hK k/\∀ i:Fin K,min (cCap K hK k) (max 4 (1/(4*(E.gap iStar i+4*rhoSeq K k))))<=γ i:=by
 intro γ;set T0:=Tepoch (k-1);set r:=rhoSeq K k;set c:=cCap K hK k;have hk6:=(mStar_ge_six hK).trans hk
 have ht0:T0<=t:=Nat.lt_succ_iff.mp ((epochOf_eq_iff (by omega) (by omega)).mp heq_ep).1
 have he0:epochOf (T0+1)=k:=by rw[epochOf_eq_iff (by omega) (by omega)];exact ⟨Nat.lt_succ_self _,Tepoch_strictMono (by omega)⟩
 set s:=sb_rS hK T0 (sb_oH ℓ (sb_pA acts (ht0.trans ht.le)))
 have hγ:γ=activeGamma hK T0 s:=(activeGamma_const_on_epoch hK (sb_oH ℓ acts) (t1:=T0) (t2:=t) ht ht0 (he0.trans heq_ep.symm)).symm
 have ho:sb_oH ℓ (sb_pA acts (ht0.trans ht.le))=sb_oH (sb_pL ℓ hkT) (sb_pA acts hkT):=obsHistory_finObliviousAdv_prefix ℓ hkT (sb_pA acts hkT)
 have hG:∀ j,|empMean s.N s.S j-E.mean j|<=confRadius K k s.N j:=by dsimp[s];rw[ho];exact hgood.1
 have hr j:confRadius K k s.N j<=r:=confRadius_le_rhoSeq hK hk6 hM2 (by dsimp[s];rw[ho,runState_N_obsHistory];exact hgood.2 j)
 have hg i:min c (max 4 (1/(4*(E.gap iStar i+4*r))))<=γ i:=by
  refine le_trans (b:=gammaTilde hK k s.N s.S i) ?_ (by rw[hγ];unfold activeGamma;rw[he0,if_pos rfl];unfold epochUpdateGamma;rw[if_neg (by omega)];exact le_max_right _ _)
  have hd:=deltaBar_le_gap_add_four_rho hK E k hbest i hG (ρ:=r) (sqrt_nonneg _) hr
  unfold gammaTilde;split_ifs with h0
  . exact min_le_left _ _
  . have hdp:0<deltaBar hK k s.N s.S i:=lt_of_le_of_ne ((le_max_left 0 _).trans (le_sup' (fun l=>max 0 _) (mem_univ ⟨0,by omega⟩))) (Ne.symm h0)
    exact min_le_min_left _ (max_le_max le_rfl (sb_od (by linarith) (by linarith)))
 refine ⟨le_antisymm (by have h:=(sb_aV hK (sb_rV hK t (sb_oH ℓ (sb_pA acts ht.le)))).2.2.2.2 iStar;rwa[heq_ep] at h) ?_,hg⟩
 have hrp:0<r:=sqrt_pos.mpr<|div_pos (log_pos (one_lt_mul_of_le_of_lt (one_le_mul_of_one_le_of_one_le (by norm_cast;omega) (one_le_pow₀ one_le_two)) (by nlinarith))) (by linarith)
 have hl:=hg iStar;rw[show E.gap iStar iStar=0 by unfold StochEnv.gap;ring,zero_add] at hl
 exact (le_min le_rfl (((le_div_iff₀ (by linarith)).mpr (by linarith)).trans (le_max_right _ _))).trans hl
end
section
private abbrev st_0:=@sum_nonneg
private abbrev st_J:=@sum_le_sum
private abbrev st_Q:=@log_le_log
private abbrev st_mm:=@mul_le_mul
private abbrev st_mn:=@mul_nonneg
private abbrev st_9:=@div_nonneg
private abbrev st_sq:=@sqrt_nonneg
private abbrev st_m6:=@mStar_ge_six
private abbrev st_W:=nhdsWithin (0:ℝ) (Set.Ioi 0)
private abbrev st_V K:=Subtype (ValidGap K)
private abbrev st_U {K} (E:StochEnv K) s:=HasUniqueBestArm E s
private abbrev st_a:=@prefixActs
private abbrev st_u:=@prefixLoss
private abbrev st_pw:=@pathWeight_finObliviousAdv_prefix
private abbrev st_C:=@runState_valid
private abbrev st_lc:=@integral_lossMeasure_const
private abbrev st_K':=@integral_lossMeasure_prefix
private abbrev st_T:=@measurable_const
private abbrev st_R:=@integrable_const
private abbrev st_8:=@measurable_pi_apply
private abbrev st_X:=@measurable_sum
private abbrev st_fs:=@integral_finset_sum
private abbrev st_gf:=@integrable_finset_sum
private abbrev st_l:=@div_le_iff₀
private abbrev st_h:=@sum_congr
private abbrev st_v:=@mem_erase
private abbrev st_cc:=@continuousAt_const
private abbrev st_ci:=@continuousAt_id
private abbrev st_nw:=@nhdsWithin_le_nhds
private abbrev st_sr:=@stochPseudoRegret
private abbrev st_B:=@Integrable
private abbrev st_ea:=@eventually_ge_atTop
private abbrev st_ag:=@activeGamma_valid
private abbrev st_Z:=@invLogLogSum
private abbrev st_F K T:=Fin T->Fin K->ℝ
private abbrev st_P {K} (hK:2<=K):=policyPi K hK
private abbrev st_A {K T} (l:st_F K T):=finObliviousAdv l
private abbrev st_m {K} (E:StochEnv K) T:=lossMeasure E T
private abbrev st_o {K T t} (l:st_F K T) (p:Fin t->Fin K):=obsHistory (st_A l) p
private abbrev st_s {K T} (hK:2<=K) t (l:st_F K T) (p:Fin t->Fin K):=runState hK t (st_o l p)
private abbrev st_p {K T} (hK:2<=K) t (l:st_F K T) (p:Fin t->Fin K):=activeP hK t (st_s hK t l p)
private abbrev st_E {K T} (hK:2<=K) (l:st_F K T) t:=detExpect (st_P hK) (st_A l) t
private abbrev st_I {K} (s:Fin K):=(univ:Finset (Fin K)).erase s
private abbrev st_L (x:ℝ):=log (log (x+100))
private abbrev st_S {K} (E:StochEnv K) (s:Fin K):=∑i∈st_I s,1/E.gap s i
private abbrev st_r {K T} (hK:2<=K) (E:StochEnv K) s t (l:st_F K T) (p:Fin t->Fin K):=∑i∈st_I s,E.gap s i*st_p hK t l p i
private abbrev st_e {K T} (hK:2<=K) (t:Fin T) (l:st_F K T) (a:Fin T->Fin K):=estLoss hK t.1 (st_s hK t.1 l (st_a a t.2.le)) (st_o l a t)
private abbrev st_b {K T} (hK:2<=K) (t:Fin T) (l:st_F K T) (a:Fin T->Fin K):=let x:=st_s hK t.1 l (st_a a t.2.le);stabVal (activeBeta t.1 x) (activeGamma hK t.1 x) (activeP hK t.1 x) (st_e hK t l a)
private abbrev st_G {K T} (hK:2<=K) (l:st_F K T) (a:Fin T->Fin K):=activeGamma hK (T-1) (st_s hK (T-1) l (st_a a (Nat.sub_le T 1)))
private abbrev st_c (K m:ℕ):=(Tepoch (m-1):ℝ)*(7*sqrt K/6)+2+77*sqrt K
private lemma st_z {a b c:ℝ} (h:a<=b) (hc:0<=c):c*a<=c*b:=mul_le_mul_of_nonneg_left h hc
private lemma st_H {a b c:ℝ} (h:a<=b) (hc:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
private lemma st_od {a b:ℝ} (ha:0<a) (h:a<=b):1/b<=1/a:=one_div_le_one_div_of_le ha h
private lemma st_dr {a b c:ℝ} (h:a<=b) (hc:0<=c):a/c<=b/c:=div_le_div_of_nonneg_right h hc
private lemma st_Y {a b:ℕ} (h:a<=b):(a:ℝ)<=b:=Nat.cast_le.mpr h
private lemma st_np {a:ℕ} (h:0<a):(0:ℝ)<a:=Nat.cast_pos.mpr h
private lemma st_n1 {a:ℕ} (h:1<=a):(1:ℝ)<=a:=Nat.one_le_cast.mpr h
private lemma st_n2 {a:ℕ} (h:2<=a):(2:ℝ)<=a:=by exact_mod_cast h
private lemma st_l2:0<log 2:=by linarith[log_two_gt]
private lemma st_O {x:ℝ} (h:4<=x):0<x:=by linarith
private lemma st_v2:(0:ℝ)<1/20:=by norm_num
private lemma st_s0 {K} k:0<=rhoSeq K k:=st_sq _
private lemma st_K {n:ℕ} (h:2<=n):0<log n:=log_pos (by exact_mod_cast (by omega:1<n))
private lemma st_ht {t T:ℕ} (ht:t<T):Tepoch (epochOf (t+1)-1)<=T:=by have:=Tepoch_pred_lt_of_pos (r:=t+1) (by omega);omega
private lemma st_Sn {K} (E:StochEnv K) {s} (hb:st_U E s):0<=st_S E s:=st_0 fun i hi=>st_9 zero_le_one (hb i (st_v.mp hi).1).le
lemma activeP_nonneg {K:ℕ} (hK:2<=K) {t:ℕ} {st:PolicyState K} (hv:ValidState hK t st) (i:Fin K):0<=activeP hK t st i:=ftrlDist_nonneg hK st.Lhat (lt_of_lt_of_le (by norm_num) (activeBeta_ge_six hv.U_ge)) (st_ag hK hv).2.2.2.1 i
lemma activeP_sum_one {K:ℕ} (hK:2<=K) {t:ℕ} {st:PolicyState K} (hv:ValidState hK t st):∑i:Fin K,activeP hK t st i=1:=ftrlDist_sum_one hK st.Lhat (lt_of_lt_of_le (by norm_num) (activeBeta_ge_six hv.U_ge)) (st_ag hK hv).2.2.2.1
def expIntRegret {K:ℕ} (hK:2<=K) (E:StochEnv K) (iStar:Fin K) (T:ℕ):ℝ:=∫ℓ,detExpect (policyPi K hK) (finObliviousAdv ℓ) T (fun acts=>pathIntRegret hK (E.gap iStar) iStar (obsHistory (finObliviousAdv ℓ) acts)) ∂(lossMeasure E T)
private abbrev st_an:=@activeP_nonneg
private abbrev st_as:=@activeP_sum_one
private abbrev st_M:=@expIntRegret
lemma measurable_activeP_fin {K T:ℕ} (hK:2<=K) (t:ℕ) (ht:t<=T) (acts:Fin T->Fin K) (i:Fin K):Measurable (fun ℓ:Fin T->Fin K->ℝ=>activeP hK t (runState hK t (obsHistory (finObliviousAdv ℓ) (prefixActs acts ht))) i):=by
 have h1:1-epsSeq (t+1)≠0:=by linarith[epsSeq_le_quarter (t+1)]
 have hr:(fun l:st_F K T=>st_p hK t l (st_a acts ht) i)=fun l=>((st_P hK).prob t (st_o l (st_a acts ht)) i-epsSeq (t+1)/K)/(1-epsSeq (t+1)):=by ext l;dsimp[st_P,policyPi,activePtilde,mixDist];field_simp[h1];ring
 rw[hr];exact ((((st_8 i).comp (((st_P hK).prob_measurable t).comp (measurable_finObsHistory (T:=T) (st_a acts ht)))).sub st_T).div st_T)
private lemma st_q {K t T} (hK:2<=K) (ht:t<=T) (l:st_F K T) (p:Fin t->Fin K) i:st_p hK t l p i=st_p hK t (st_u l ht) p i:=by simp only[st_p,st_s,st_o,st_A,obsHistory_finObliviousAdv_prefix l ht p]
private lemma st_w {K t T} (hK:2<=K) (E:StochEnv K) (ht:t<=T) (p:Fin t->Fin K):Measurable (fun l:st_F K T=>pathWeight (st_P hK) (st_A l) p):=by convert (measurable_finPathWeight (st_P hK) p).comp (measurePreserving_prefixLoss_fin E ht).measurable using 1;ext l;exact st_pw _ l ht p
private lemma st_y {K t T} (hK:2<=K) (E:StochEnv K) (ht:t<=T) (p:Fin t->Fin K) i:Measurable (fun l:st_F K T=>st_p hK t l p i):=by convert (measurable_activeP_fin hK t le_rfl p i).comp (measurePreserving_prefixLoss_fin E ht).measurable using 1;ext l;exact st_q hK ht l p i
private lemma st_d {K t T} (hK:2<=K) (E:StochEnv K) (ht:t<=T) {C:ℝ} {f:st_F K T->(Fin t->Fin K)->ℝ} (hm:∀p,Measurable fun l=>f l p) (hb:∀l p,|f l p|<=C):st_B (fun l=>st_E hK l t (f l)) (st_m E T):=Integrable.of_bound (st_X _ fun p _=>(st_w hK E ht p).mul (hm p)).aestronglyMeasurable C (Eventually.of_forall fun l=>by rw[norm_eq_abs];exact detExpect_abs_le _ _ _ (hb l))
private lemma st_g {K} (E:StochEnv K) s i:E.gap s i<=1:=by unfold StochEnv.gap;linarith[(E.mean_mem_Icc i).2,(E.mean_mem_Icc s).1]
private lemma st_n {K T} (hK:2<=K) (E:StochEnv K) {s} (hb:st_U E s) t (l:st_F K T) (p:Fin t->Fin K):0<=st_r hK E s t l p:=st_0 fun i _=>st_mn (E.gap_nonneg_of_uniqueBest hb i) (st_an hK (st_C hK t _) i)
private lemma st_1 {K T} (hK:2<=K) (E:StochEnv K) s t (l:st_F K T) (p:Fin t->Fin K):st_r hK E s t l p<=1:=by have hv:=st_C hK t (st_o l p);exact (st_J fun i _=>mul_le_of_le_one_left (st_an hK hv i) (st_g E s i)).trans ((sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _=>st_an hK hv i).trans_eq (st_as hK hv))
private lemma st_i {K} (hK:2<=K) (E:StochEnv K) {s} (hb:st_U E s) t:st_B (fun l:st_F K t=>st_E hK l t (st_r hK E s t l)) (st_m E t):=st_d hK E le_rfl (C:=1) (fun p=>st_X _ fun i _=>st_T.mul (measurable_activeP_fin hK t le_rfl p i)) (fun l p=>by rw[abs_of_nonneg (st_n hK E hb t l p)];exact st_1 hK E s t l p)
private lemma st_j {K} (E:StochEnv K) {t T} (ht:t<=T) {f:st_F K t->ℝ} (hf:st_B f (st_m E t)):st_B (fun l:st_F K T=>f (st_u l ht)) (st_m E T):=by
 have m:=measurePreserving_prefixLoss_fin E ht;have h:st_B f ((st_m E T).map fun l=>st_u l ht):=by rwa[m.map_eq]
 exact (integrable_map_measure h.aestronglyMeasurable m.measurable.aemeasurable).mp h
private lemma st_k {K T} (hK:2<=K) (E:StochEnv K) s {t} (ht:t<=T) (l:st_F K T):st_E hK l t (st_r hK E s t l)=st_E hK (st_u l ht) t (st_r hK E s t (st_u l ht)):=st_h rfl fun p _=>by simp only[st_r,st_A,st_pw _ l ht p,st_q hK ht l p]
private lemma st_2 {K T} {hK:2<=K} (hT:1<=T) s {t} {x:PolicyState K} (hv:ValidState hK t x) {w:Fin K->ℝ} (hw:∀i,w i∈Set.Icc (0:ℝ) 1):|∑i,w i*(activeP hK t x i-compQ T s i)|<=2:=(abs_sum_le_sum_abs _ _).trans ((st_J fun i _=>by
  have:=st_an hK hv i;have:=compQ_pos hK hT s i;rw[abs_mul,abs_of_nonneg (hw i).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hw i).2).trans (abs_le.mpr ⟨by linarith,by linarith⟩):
  ∑i,|w i*(activeP hK t x i-compQ T s i)|<=∑i,(activeP hK t x i+compQ T s i)).trans_eq (by rw[sum_add_distrib,st_as hK hv,compQ_sum_one hK hT s];norm_num))
private lemma st_f {K T} (hK:2<=K) (q:Fin K->ℝ) (t:Fin T) (l:st_F K T):st_E hK l T (fun a=>∑i,st_e hK t l a i*(st_p hK t.1 l (st_a a t.2.le) i-q i))=st_E hK l t.1 (fun p=>∑i,clamp01 (l t i)*(st_p hK t.1 l p i-q i)):=by
 let f (p:Fin t.1->Fin K) j:=∑i,estLoss hK t.1 (st_s hK t.1 l p) (j,(st_A l).loss t.1 p j) i*(st_p hK t.1 l p i-q i);rw[st_E,show (fun a=>∑i,st_e hK t l a i*(st_p hK t.1 l (st_a a t.2.le) i-q i))=fun a=>f (st_a a t.2.le) (a t) from rfl,detExpect_round];refine st_h rfl fun p _=>congrArg _ ?_;dsimp;let x:=st_s hK t.1 l p;let v:=(st_A l).loss t.1 p;have hi:∑j,(st_P hK).prob t.1 (st_o l p) j*f p j=∑i,(∑j,activePtilde hK t.1 x j*estLoss hK t.1 x (j,v j) i)*(st_p hK t.1 l p i-q i):=by simp_rw[f,mul_sum];rw[sum_comm];exact st_h rfl fun _ _=>by rw[sum_mul];exact st_h rfl fun _ _=>by dsimp[st_P,policyPi,x,v];ring
 rw[hi];exact st_h rfl fun i _=>by rw[estLoss_unbiased hK (st_C hK t.1 _) v i];dsimp[v,st_A,finObliviousAdv];rw[if_pos t.2]
private lemma st_N {K} (hK:2<=K) (s:Fin K):(st_I s).Nonempty:=by obtain ⟨j,_,hj⟩:=exists_mem_ne (show 1<(univ:Finset (Fin K)).card by simp;omega) s;exact ⟨j,st_v.mpr ⟨hj,mem_univ j⟩⟩
private lemma st_D {K} (hK:2<=K) (E:StochEnv K) {s} (hb:st_U E s):∃d>0,∀i∈st_I s,d<=E.gap s i:=⟨(st_I s).inf' (st_N hK s) (E.gap s),(lt_inf'_iff (st_N hK s)).mpr fun i hi=>hb i (st_v.mp hi).1,fun _ hi=>inf'_le _ hi⟩
private lemma st_x {m t} (h:Tepoch (m-1)<=t):m<=epochOf (t+1):=by by_contra h0;push_neg at h0;have:=le_Tepoch_epochOf (t+1);have:=Tepoch_mono (show epochOf (t+1)<=m-1 by omega);omega
private lemma st_3 {T:ℕ} (hT:2<=T):log ((T:ℝ)+1)<=2*log T:=by have h:=st_n2 hT;simpa[log_pow] using st_Q (by linarith) (show (T:ℝ)+1<=(T:ℝ)^2 by nlinarith)
private lemma st_4 T:0<=st_Z T:=st_0 fun _ _=>by positivity
private lemma st_t {f:ℕ->ℝ} (ht:Tendsto (fun n:ℕ=>f n/log n) atTop (nhds 0)) (hf:∀n,0<=f n) {c:ℝ} (hc:0<c):∃N,∀n≥N,2<=n->f n<=c*log n:=by obtain ⟨N,hN⟩:=(Metric.tendsto_atTop.mp ht) c hc;refine ⟨N,fun n hn h2=>?_⟩;have hl:=st_K h2;have h:=hN n hn;rw[dist_eq,sub_zero,abs_of_nonneg (st_9 (hf n) hl.le)] at h;exact ((div_lt_iff₀ hl).mp h).le
private lemma st_5 (x:ℝ):∃N:ℕ,∀T≥N,x<log T:=by obtain ⟨N,hN⟩:=exists_nat_gt (exp x);exact ⟨N,fun T hT=>by simpa[log_exp] using log_lt_log (exp_pos x) (hN.trans_le (st_Y hT))⟩
private lemma st_6 {a b c d:ℝ} (ha:0<a) (hb:0<b) (hc:0<c) (hd:0<d) (h:1<=(c*d)^2*(a*b)):1/(c*sqrt (a*b))<=d:=by rw[st_l (mul_pos hc (sqrt_pos.mpr (mul_pos ha hb)))];have h1:(1:ℝ)<=sqrt ((c*d)^2*(a*b)):=(le_sqrt zero_le_one (by positivity)).mpr (by linarith);rw[sqrt_mul (sq_nonneg _),sqrt_sq (mul_pos hc hd).le] at h1;linarith[show d*(c*sqrt (a*b))=c*d*sqrt (a*b) by ring]
private lemma st_7 {k t} (hk:6<=k) (e:epochOf (t+1)=k):epsSeq (t+1)<=epsSeq (Tepoch (k-1)):=epsSeq_anti (by rw[Tepoch_pos (by omega)];exact Nat.one_le_two_pow) ((epochOf_eq_iff (by omega) (by omega)).mp e).1.le
lemma integrable_pathIntRegret {K:ℕ} (hK:2<=K) (E:StochEnv K) {iStar:Fin K} (hbest:HasUniqueBestArm E iStar) (T:ℕ):Integrable (fun ℓ:Fin T->Fin K->ℝ=>detExpect (policyPi K hK) (finObliviousAdv ℓ) T (fun acts=>pathIntRegret hK (E.gap iStar) iStar (obsHistory (finObliviousAdv ℓ) acts))) (lossMeasure E T):=st_d hK E le_rfl (C:=T) (fun a=>st_X _ fun t _=>st_X _ fun i _=>st_T.mul (measurable_activeP_fin hK t.1 t.2.le a i)) (fun l a=>by rw[abs_of_nonneg (st_0 fun t _=>st_n hK E hbest t.1 l (st_a a t.2.le))];exact (st_J fun t _=>st_1 hK E iStar t.1 l (st_a a t.2.le)).trans_eq (by simp))
lemma expIntRegret_eq_sum {K:ℕ} (hK:2<=K) (E:StochEnv K) {iStar:Fin K} (hbest:HasUniqueBestArm E iStar) (T:ℕ):expIntRegret hK E iStar T=∑t:Fin T,∫ℓ,detExpect (policyPi K hK) (finObliviousAdv ℓ) t.1 (fun p=>∑i∈univ.erase iStar,E.gap iStar i*activeP hK t.1 (runState hK t.1 (obsHistory (finObliviousAdv ℓ) p)) i) ∂(lossMeasure E t.1):=by
 have hd (l:st_F K T):st_E hK l T (fun a=>pathIntRegret hK (E.gap iStar) iStar (st_o l a))=∑t:Fin T,st_E hK (st_u l t.2.le) t.1 (st_r hK E iStar t.1 (st_u l t.2.le)):=by unfold pathIntRegret st_E;rw[detExpect_sum];exact st_h rfl fun t _=>(detExpect_prefix _ _ t.2.le (st_r hK E iStar t.1 l)).trans (st_k hK E iStar t.2.le l)
 unfold expIntRegret;simp_rw[hd];rw[st_fs _ fun t _=>st_j E (t:=t.1) t.2.le (st_i hK E hbest t.1)];exact st_h rfl fun t _=>st_K' E t.2.le _ (st_i hK E hbest t.1).aestronglyMeasurable
lemma stochPseudoRegret_le_expIntRegret {K:ℕ} (hK:2<=K) (E:StochEnv K) {iStar:Fin K} (hbest:HasUniqueBestArm E iStar) (T:ℕ):stochPseudoRegret hK (policyPi K hK) E T<=expIntRegret hK E iStar T+(1+2*sqrt (log ((T:ℝ)+1))):=by
 revert iStar hbest;intro s hb;rw[stochPseudoRegret_eq_bestArm hK (st_P hK) E T hb,randArmRegret_stoch_eq_mean_sum,expIntRegret_eq_sum hK E hb T];have hs:∑t:Fin T,∫l,st_E hK l t.1 (fun p=>∑i,(st_P hK).prob t.1 (st_o l p) i*(E.mean i-E.mean s)) ∂(st_m E t.1)<=
   ∑t:Fin T,((∫l,st_E hK l t.1 (st_r hK E s t.1 l) ∂(st_m E t.1))+epsSeq (t.1+1)):=st_J fun t _=>by
  have h1:=st_d hK E (t:=t.1) le_rfl (C:=1) (f:=fun l p=>∑i,(st_P hK).prob t.1 (st_o l p) i*(E.mean i-E.mean s))
   (fun p=>st_X _ fun i _=>((st_8 i).comp (((st_P hK).prob_measurable t.1).comp (measurable_finObsHistory (T:=t.1) p))).mul st_T)
   (fun l p=>by change |∑i,(st_P hK).prob t.1 (st_o l p) i*E.gap s i|<=1;rw[abs_of_nonneg (st_0 fun i _=>st_mn ((st_P hK).prob_nonneg _ _ _) (E.gap_nonneg_of_uniqueBest hb i))];exact (st_J fun i _=>mul_le_of_le_one_right ((st_P hK).prob_nonneg _ _ _) (st_g E s i)).trans_eq ((st_P hK).prob_sum_one _ _))
  have h2:=st_i hK E hb t.1;rw[<-st_lc E (epsSeq (t.1+1)),<-integral_add h2 (st_R _)];refine integral_mono h1 (h2.add (st_R _)) fun l=>?_;rw[st_E,<-detExpect_const (st_P hK) _ t.1 (epsSeq (t.1+1)),<-detExpect_add];refine detExpect_mono (st_P hK) _ t.1 fun p=>?_;have hv:=st_C hK t.1 (st_o l p);have hm:=mixDist_loss_excess hK (st_an hK hv) (fun i=>⟨E.gap_nonneg_of_uniqueBest hb i,st_g E s i⟩) (epsSeq_nonneg (r:=t.1+1) (by omega));have he:∑i,st_p hK t.1 l p i*E.gap s i=st_r hK E s t.1 l p:=by rw[<-add_sum_erase _ _ (mem_univ s),show E.gap s s=0 by unfold StochEnv.gap;ring,mul_zero,zero_add];exact st_h rfl fun _ _=>mul_comm _ _
  change ∑i,mixDist (st_p hK t.1 l p) (epsSeq (t.1+1)) i*E.gap s i<=_;rw[<-he];linarith
 rw[sum_add_distrib,Fin.sum_univ_eq_sum_range fun t=>epsSeq (t+1)] at hs;linarith[lemma6_eps_sum_upper T]
lemma expIntRegret_sub_one_le_ftrl {K T:ℕ} (hK:2<=K) (hT:1<=T) (E:StochEnv K) {iStar:Fin K} (hbest:HasUniqueBestArm E iStar):let P:=policyPi K hK;let q:=compQ T iStar;expIntRegret hK E iStar T-1<=∑t:Fin T,∫ℓ,detExpect P (finObliviousAdv ℓ) T (fun acts=>∑i:Fin K,estLoss hK t.1 (runState hK t.1 (obsHistory (finObliviousAdv ℓ) (prefixActs acts t.2.le))) (obsHistory (finObliviousAdv ℓ) acts t) i*(activeP hK t.1 (runState hK t.1 (obsHistory (finObliviousAdv ℓ) (prefixActs acts t.2.le))) i-q i)) ∂(lossMeasure E T):=by
 intro P q;rw[expIntRegret_eq_sum hK E hbest T,show (1:ℝ)=∑_t:Fin T,(1/(T:ℝ)) by simp[(st_np (by omega:0<T)).ne'],<-sum_sub_distrib];refine st_J fun t _=>?_;let b1:=Nat.succ_le_of_lt t.2;let b2:=Nat.le_succ t.1;let F (y:st_F K (t.1+1)) p:=∑i,clamp01 (y (Fin.last t.1) i)*(st_p hK t.1 y p i-q i);let G (x:st_F K t.1) p:=∑i,E.mean i*(st_p hK t.1 x p i-q i);let g y:=st_E hK y t.1 (F y);have hr (l:st_F K T):detExpect P (st_A l) T (fun a=>∑i,st_e hK t l a i*(st_p hK t.1 l (st_a a t.2.le) i-q i))=g (st_u l b1):=
  (st_f hK q t l).trans<| st_h rfl fun p _=>by have h:prefixLoss (st_u l b1) b2=prefixLoss l t.2.le:=rfl;rw[st_pw _ l t.2.le p,st_pw _ (st_u l b1) b2 p,h];exact congrArg _ (st_h rfl fun i _=>by rw[st_q hK t.2.le l p i,st_q hK b2 (st_u l b1) p i];dsimp[st_u];rw[h];rfl)
 have hg:=st_d hK E b2 (C:=2) (f:=F) (fun p=>st_X _ fun i _=>(measurable_clamp01.comp ((st_8 i).comp (st_8 (Fin.last t.1)))).mul ((st_y hK E b2 p i).sub st_T)) (fun y p=>st_2 hT iStar (st_C hK t.1 _) fun _=>clamp01_mem _);simp_rw[hr];rw[st_K' E b1 g hg.aestronglyMeasurable,integral_lossMeasure_succ E g hg];have hp (x:st_F K t.1):∫z,g (Fin.snoc x z) ∂E.ν=st_E hK x t.1 (G x):=by
  have hs z:prefixLoss (Fin.snoc x z) b2=x:=by ext s k;simp[prefixLoss,Fin.snoc,s.2]
  have hc i:st_B (fun z:Fin K->ℝ=>clamp01 (z i)) E.ν:=Integrable.of_bound (measurable_clamp01.comp (st_8 i)).aestronglyMeasurable 1 (Eventually.of_forall fun z=>by rw[norm_eq_abs,abs_of_nonneg (clamp01_mem _).1];exact (clamp01_mem _).2);have hi z:g (Fin.snoc x z)=∑p:Fin t.1->Fin K,pathWeight (st_P hK) (st_A x) p*∑i,clamp01 (z i)*(st_p hK t.1 x p i-q i):=
   st_h rfl fun p _=>by rw[st_pw _ (Fin.snoc x z) b2 p,hs z];exact congrArg _ (st_h rfl fun i _=>by rw[st_q hK b2 (Fin.snoc x z) p i];dsimp[st_u];rw[hs z,Fin.snoc_last])
  simp_rw[hi];rw[st_fs _ fun p _=>(st_gf _ fun i _=>(hc i).mul_const _).const_mul _];exact st_h rfl fun p _=>by simp_rw[integral_const_mul,st_fs _ fun i _=>(hc i).mul_const _,integral_mul_const];exact congrArg _ (st_h rfl fun i _=>congrArg (·*_) (integral_congr_ae (by filter_upwards[E.support_Icc] with z hz;exact clamp01_eq_of_mem (hz i))))
 simp_rw[hp];have L:=st_i hK E hbest t.1;have R:=st_d hK E (t:=t.1) le_rfl (C:=2) (f:=G) (fun p=>st_X _ fun i _=>st_T.mul ((measurable_activeP_fin hK t.1 le_rfl p i).sub st_T)) (fun x p=>st_2 hT iStar (st_C hK t.1 _) E.mean_mem_Icc);rw[<-st_lc E (1/(T:ℝ)),<-integral_sub L (st_R _)];refine integral_mono (L.sub (st_R _)) R fun x=>?_;rw[st_E,<-detExpect_const P _ t.1 (1/(T:ℝ)),<-detExpect_sub];refine detExpect_mono P _ t.1 fun p=>?_;have hv:=st_C hK t.1 (st_o x p);have h2:st_r hK E iStar t.1 x p-G x p=(∑i,E.mean i*q i)-E.mean iStar:=by
  have he:st_r hK E iStar t.1 x p=∑i,(E.mean i-E.mean iStar)*st_p hK t.1 x p i:=by rw[<-add_sum_erase _ _ (mem_univ iStar),sub_self,zero_mul,zero_add];rfl
  rw[he];dsimp[G];simp_rw[sub_mul,mul_sub];rw[sum_sub_distrib,sum_sub_distrib,<-mul_sum,st_as hK hv,mul_one];ring
 linarith[compQ_loss_excess hK hT iStar E.mean_mem_Icc]
lemma psiLB_compQ_stoch_le {K T m2:ℕ} (hK:2<=K) (hm2:mStar K hK<=m2) (hT:Tepoch m2<T) (iStar:Fin K) {γ:Fin K->ℝ} (_hγ_nn:∀i,0<=γ i) (hγ_le:∀i,γ i<=cCap K hK (epochOf T)):psiLB γ (compQ T iStar)<=1+∑i∈univ.erase iStar,log ((K:ℝ)*(T:ℝ))*γ i:=by
 revert iStar γ _hγ_nn hγ_le;intro s g _ hgl;let e:=epochOf T;let q0:=compQ T s s;have t0:256<=T:=by have:=Tepoch_mono (show 5<=m2 by have:=st_m6 hK;omega);have:=Tepoch_pos (k:=5) (by omega);omega
 have h1:1<=T:=by omega
 have h6:6<=epochOf T:=by have:m2<epochOf T:=(by by_contra h;push_neg at h;have:=le_Tepoch_epochOf T;have:=Tepoch_mono h;omega);have:=st_m6 hK;omega
 unfold psiLB;rw[<-add_sum_erase _ _ (mem_univ s),neg_add,<-sum_neg_distrib];have hb:-(g s*log q0)<=1:=by
  have t2:=st_n2 (by omega:2<=T);have tp:(0:ℝ)<T:=by linarith
  have qg:1-1/(T:ℝ)<=q0:=by dsimp[q0];unfold compQ;rw[if_pos rfl];linarith[div_pos one_pos (mul_pos (st_np (by omega:0<K)) tp)]
  have qp:0<1-1/(T:ℝ):=by linarith[st_od two_pos t2]
  have nl:-log q0<=2/(T:ℝ):=by
   have h2:=log_le_sub_one_of_pos (inv_pos.mpr qp);rw[log_inv] at h2;have h3:(1-1/(T:ℝ))⁻¹ - 1=1/((T:ℝ)-1):=by field_simp[tp.ne',show (T:ℝ)-1≠0 by linarith];ring
   linarith[st_Q qp qg,(div_le_div_iff₀ (by linarith:(0:ℝ)<T-1) tp).mpr (by linarith:1*(T:ℝ)<=2*(T-1))]
  have hc:cCap K hK e<=(T:ℝ)/2:=(cCap_le_hCap hK e).trans<| by
   unfold hCap;rw[if_neg (by dsimp[e];omega)];have a1:1<=sqrt K:=(le_sqrt zero_le_one (Nat.cast_nonneg K)).mpr (by simpa using st_n1 (by omega:1<=K));have a2:1<=log ((Tepoch e:ℝ)+2):=by linarith[log_101_gt_four,st_Q (by norm_num:(0:ℝ)<101) (by exact_mod_cast (by dsimp[e];have:=le_Tepoch_epochOf T;omega:101<=Tepoch e+2):(101:ℝ)<=(Tepoch e:ℝ)+2)]
   have a3:sqrt (Tepoch (e-1))<=T:=(sqrt_le_left (by positivity)).mpr (by have:=st_Y (Tepoch_pred_lt_of_pos h1).le;nlinarith);have a4:1<=sqrt K*log ((Tepoch e:ℝ)+2):=by nlinarith
   rw[st_l (by positivity)];nlinarith
  have nn:0<=-log q0:=by
   have q1:q0<=1:=by dsimp[q0];unfold compQ;rw[if_pos rfl];have:=st_n2 hK;linarith[st_od tp (show (T:ℝ)<=(K:ℝ)*T by nlinarith)]
   linarith[log_nonpos (compQ_pos hK h1 s s).le q1]
  exact ((show -(g s*log q0)=g s*(-log q0) by ring).trans_le (st_mm (hgl s) nl nn (cCap_nonneg hK _))).trans ((st_H hc (by positivity)).trans_eq (by field_simp[tp.ne']))
 rw[show ∑i∈st_I s,-(g i*log (compQ T s i))=∑i∈st_I s,log ((K:ℝ)*T)*g i from
  st_h rfl fun i hi=>by unfold compQ;rw[if_neg (st_v.mp hi).1,zero_add,one_div,log_inv];ring];linarith
lemma exists_m2 {K:ℕ} (hK:2<=K) {Δmin η:ℝ} (hΔmin_pos:0<Δmin) (hη:0<η):∃m2:ℕ,mStar K hK<=m2/\∀k≥m2,cCap K hK k=(k:ℝ)/\max 4 (1/(4*Δmin))<(k:ℝ)/\1/(η^2*Δmin)<(k:ℝ)/\ 2<=Mprev K k/\16*rhoSeq K k*cCap K hK k<=1/\epsSeq (Tepoch (k-1))<=min η (1/100)/\ 4*rhoSeq K k<=η*Δmin/\(log (log ((Tepoch k:ℝ)+100)))^2*((2:ℝ)⁻¹^k+(K:ℝ)*exp (-0.15*Mprev K k))<=η/49:=by
 revert Δmin η hΔmin_pos hη;intro d e hd he;obtain ⟨kc,cm,c1⟩:=eventually_cCap_eq_nat hK;obtain ⟨kp,_,p1⟩:=lemma9_bad_prob_decay hK (e/49) (by linarith);obtain ⟨kr,_,r1⟩:=lemma9_rho_decay hK (min (1/16) (e*d/4)) (lt_min (by norm_num) (by positivity));obtain ⟨kn,n1⟩:=exists_nat_gt (max (max 4 (1/(4*d))) (1/(e^2*d)));set e0:=min e (1/100);have o0:0<e0:=lt_min he (by norm_num);obtain ⟨ke,e1⟩:=exists_nat_gt (1/e0+10);refine ⟨max kc (max kp (max kr (max kn (max ke 6)))),cm.trans (le_max_left _ _),fun k hk=>?_⟩;have hn:=n1.trans_le (st_Y (by omega:kn<=k));have hr:=r1 k (by omega);have he':epsSeq (Tepoch (k-1))<=e0:=by
  have tk:(k:ℝ)<=Tepoch (k-1):=st_Y (by rw[Tepoch_pos (by omega)];exact le_trans (by have:=Nat.lt_two_pow_self (n:=k-1);omega) Nat.lt_two_pow_self.le);have hp:=st_np (by omega:0<k);have sq:1<=sqrt (log ((Tepoch (k-1):ℝ)+10)):=by simpa using sqrt_le_sqrt (by simpa[log_exp] using st_Q (exp_pos 1) (by linarith[exp_one_bounds.2]):1<=log ((Tepoch (k-1):ℝ)+10))
  exact ((min_le_right _ _).trans ((st_od (by linarith) (by nlinarith)).trans (st_od hp tk))).trans ((st_l hp).mpr (by linarith[(div_lt_iff₀ o0).mp (show 1/e0<k by linarith[e1.trans_le (st_Y (by omega:ke<=k))])]))
 exact ⟨c1 k (by omega),(le_max_left _ _).trans_lt hn,(le_max_right _ _).trans_lt hn,hr.1,by linarith[hr.2.2.trans (min_le_left _ _)],he',by linarith[hr.2.1.trans (min_le_right _ _)],(p1 k (by omega)).1⟩
theorem stoch_master_bound {K:ℕ} (hK:2<=K) (E:StochEnv K) {iStar:Fin K} (hbest:HasUniqueBestArm E iStar) {Δmin η α:ℝ} (hΔmin_pos:0<Δmin) (hΔmin_le:∀i∈univ.erase iStar,Δmin<=E.gap iStar i) (hη_pos:0<η) (hα_ge:1/4<=α) {m2:ℕ} (hm2_m:mStar K hK<=m2) (hm2_prop:∀k≥m2,cCap K hK k=(k:ℝ)/\max 4 (1/(4*Δmin))<(k:ℝ)/\1/(η^2*Δmin)<(k:ℝ)/\ 2<=Mprev K k/\16*rhoSeq K k*cCap K hK k<=1/\epsSeq (Tepoch (k-1))<=min η (1/100)/\4*rhoSeq K k<=η*Δmin/\ (log (log ((Tepoch k:ℝ)+100)))^2*((2:ℝ)⁻¹^k+(K:ℝ)*exp (-0.15*Mprev K k))<=η/49) (hgood_coeff:∀k≥m2,∀t:ℕ,epochOf (t+1)=k->∀γ:Fin K->ℝ,γ iStar=cCap K hK k->(∀i:Fin K,4<=γ i)->(∀i∈univ.erase iStar,max 4 (1/(4*(E.gap iStar i+4*rhoSeq K k)))<=γ i)->∀i∈univ.erase iStar,((1+chiBound hK (epsSeq (t+1)) γ)/(8*(1-epsSeq (t+1))))*(1/γ i+1/(2*sqrt (γ i*γ iStar)))<=α*E.gap iStar i) {EGamma:Fin K->ℝ} (hEGamma:∀T:ℕ,1<=T->∀i∈univ.erase iStar,∫ℓ,detExpect (policyPi K hK) (finObliviousAdv ℓ) T (fun acts=>activeGamma hK (T-1) (runState hK (T-1) (obsHistory (finObliviousAdv ℓ) (prefixActs acts (Nat.sub_le T 1)))) i) ∂(lossMeasure E T)<=EGamma i) {T:ℕ} (hT_gt:Tepoch m2<T):(1-α - η)*expIntRegret hK E iStar T<=(∑i∈univ.erase iStar,EGamma i)*log ((K:ℝ)*(T:ℝ))+η*(∑i∈univ.erase iStar,1/E.gap iStar i)*log (T:ℝ)+((Tepoch (m2-1):ℝ)*(7*sqrt K/6)+2+77*sqrt K+(invLogLogSum T/(2*η))*(∑i∈univ.erase iStar,1/E.gap iStar i)+8*(K:ℝ)*(log (log ((T:ℝ)+100)))^2/(η*Δmin)):=by
 revert iStar hbest Δmin η α hΔmin_pos hΔmin_le hη_pos hα_ge m2 hm2_m hm2_prop hgood_coeff EGamma hEGamma T hT_gt;intro s hb d e a hd hl he ha m hm hp gc G hG T hT;let q:=compQ T s;let L:=log ((K:ℝ)*T);let U:=st_m E T;have h6:6<=m:=(st_m6 hK).trans hm;have t2:2<=T:=by have:=Tepoch_mono (show 1<=m by omega);have:=Tepoch_pos (k:=1) (by omega);omega
 have t1:1<=T:=by omega
 let c:=77*sqrt K+(st_Z T/(2*e))*st_S E s+8*K*st_L T^2/(e*d);let f (l:st_F K T) (t:Fin T):=st_E hK l T fun x=>∑i,st_e hK t l x i*(st_p hK t.1 l (st_a x t.2.le) i-q i);let g (l:st_F K T) i:=st_E hK l T fun x=>st_G hK l x i;let p (l:st_F K T):=st_E hK l T fun x=>pathIntRegret hK (E.gap s) s (st_o l x);let u (l:st_F K T) (t:Fin T):=if _:Tepoch (m-1)<=t.1 then a*st_E hK l t.1 (st_r hK E s t.1 l)+(49*st_L (Tepoch (epochOf (t.1+1)))^2/((t.1+1:ℕ):ℝ))*st_S E s*st_E hK (st_u l (st_ht t.2)) (Tepoch (epochOf (t.1+1)-1)) (badEventInd hK E (epochOf (t.1+1)) (st_u l (st_ht t.2))) else 7*sqrt K/6;let A l:=1+∑i∈st_I s,L*g l i;let B l:=e*p l+c;let C l:=∑t,u l t;have h8 k:st_B (fun l0:st_F K (Tepoch (k-1))=>st_E hK l0 (Tepoch (k-1)) (badEventInd hK E k l0)) (st_m E (Tepoch (k-1))):=
  st_d hK E le_rfl (C:=1) (fun x=>measurable_badEventInd hK E k x) (fun _ _=>by dsimp[badEventInd];split_ifs<;>norm_num)
 have sp l (t:Fin T):st_E hK l T (st_b hK t l)<=u l t:=by
  let F (p:Fin t.1->Fin K) j:=let x:=st_s hK t.1 l p;stabVal (activeBeta t.1 x) (activeGamma hK t.1 x) (activeP hK t.1 x) (estLoss hK t.1 x (j,(st_A l).loss t.1 p j));rw[st_E,show st_b hK t l=fun x=>F (st_a x t.2.le) (x t) from rfl,detExpect_round];dsimp[u];split_ifs with ht
  . set k:=epochOf (t.1+1);have hk:=st_x ht;have km:=hm.trans hk;have pk:=hp k hk;have h1:Tepoch (k-1)<=t.1:=Nat.lt_succ_iff.mp (Tepoch_pred_lt_of_pos (r:=t.1+1) (by omega));let h2:=st_ht t.2;let W:=badEventInd hK E k (st_u l h2);have b2:st_E hK (st_u l h2) (Tepoch (k-1)) W=st_E hK l t.1 (fun p=>W (st_a p h1)):=by
     unfold st_E;rw[detExpect_prefix _ _ h1];exact st_h rfl fun p0 _=>by rw[st_pw _ l h2 p0]
    rw[show st_E hK (st_u l h2) (Tepoch (k-1)) _=_ from b2];unfold st_E;rw[<-detExpect_smul,<-detExpect_smul,<-detExpect_add];refine detExpect_mono (st_P hK) _ t.1 fun p=>?_;set x:=st_s hK t.1 l p;have hv:=st_C hK t.1 (st_o l p);have p0:=st_an hK hv;have p1:=st_as hK hv;by_cases hg:goodEventPred hK E k (st_u l h2) (st_a p h1)
    . rw[show W (st_a p h1)=0 by dsimp[W];unfold badEventInd;rw[if_pos hg],mul_zero,add_zero];let y:Fin T->Fin K:=fun j=>if hj:j.1<t.1 then p ⟨j.1,hj⟩ else ⟨0,by omega⟩;have q1:prefixActs y t.2.le=p:=by ext j;dsimp[prefixActs,y];rw[if_pos j.2]
      have q2:prefixActs y h2=prefixActs p h1:=by ext j;dsimp[prefixActs,y];rw[dif_pos (Nat.lt_of_lt_of_le j.2 h1)]
      have h9:=lemma9_goodEvent_gamma_bounds hK E hb km pk.2.2.2.1 pk.2.2.2.2.1 t.2 rfl h2 l y (by rwa[q2]);rw[q1] at h9;have hc:=gc k hk t.1 rfl (activeGamma hK t.1 x) h9.1 (fun i=>((st_ag hK hv).2.2.1 km i).1) fun i hi=>by have:=h9.2 i;rwa[min_eq_right (by rw[pk.1];exact (max_le_max le_rfl (st_od (by linarith) (by linarith[hl i hi,st_s0 (K:=K) k]))).trans pk.2.1.le)] at this
      refine (lemma8_lb_stability hK hv km ((st_A l).loss_mem t.1 p) s).trans ?_;rw[mul_sum,mul_sum]
      exact st_J fun i hi=>(by ring:_=activeP hK t.1 x i*_).trans_le ((st_z (hc i hi) (p0 i)).trans_eq (by ring))
    . rw[show W (st_a p h1)=1 by dsimp[W];unfold badEventInd;rw[if_neg hg],mul_one];let K1:=st_L (Tepoch k);let r:ℝ:=((t.1+1:ℕ):ℝ);let r0:=sqrt r;have l0:st_L r<=K1:=st_Q (by linarith[log_101_gt_four,st_Q (by norm_num:(0:ℝ)<101) (by linarith[st_n1 (by omega:1<=t.1+1)]:(101:ℝ)<=r+100)]) (st_Q (by positivity) (by linarith[st_Y (le_Tepoch_epochOf (t.1+1))]));have h7:=(div_le_div_of_nonneg_left (by norm_num:(0:ℝ)<=7) (bSeq_pos (by omega)) (le_max_right _ _:bSeq (t.1+1)<=activeBeta t.1 x)).trans (by unfold bSeq bSeqFun;rw[div_div_eq_mul_div];exact st_dr (by linarith) (st_sq _):7/bSeq (t.1+1)<=7*K1/r0);have a2:(7*K1/r0)*∑i∈st_I s,sqrt (activeP hK t.1 x i)<=(1/4)*st_r hK E s t.1 l p+(49*K1^2/r)*st_S E s:=by
       rw[mul_sum,mul_sum,mul_sum,<-sum_add_distrib];refine st_J fun i hi=>?_;have D:=hb i (st_v.mp hi).1;have h:=amgm_weighted (a:=sqrt (activeP hK t.1 x i)) (b:=7*K1/r0) (c:=E.gap s i/4) (by linarith);rw[sq_sqrt (p0 i),div_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),mul_comm (sqrt _)] at h;exact h.trans_eq (by dsimp[x,st_p,r];field_simp[D.ne',(st_np (by omega:0<t.1+1)).ne'];ring)
      have h0:0<=7*K1/r0:=st_9 (by linarith[log_log_add100_gt_one (show (1:ℝ)<=Tepoch k by rw[Tepoch_pos (by omega)];exact st_n1 Nat.one_le_two_pow)]) (st_sq _);exact (((lemma5_adv_stability hK hv ((st_A l).loss_mem t.1 p)).trans ((show 7*zPot (activeP hK t.1 x)/activeBeta t.1 x=(7/activeBeta t.1 x)*zPot (activeP hK t.1 x) by ring).trans_le (st_H h7 (zPot_nonneg p0 p1)))).trans (st_z (lemma4_zPot_le_tail p0 p1 s) h0)).trans (a2.trans (by nlinarith only[st_n hK E hb t.1 l p,ha]))
  . refine detExpect_le_const (st_P hK) _ t.1 fun p=>?_;have hv:=st_C hK t.1 (st_o l p)
    exact (lemma5_adv_stability hK hv ((st_A l).loss_mem t.1 p)).trans ((st_dr (by linarith[zPot_le_sqrt_K (st_an hK hv) (st_as hK hv)]) (by linarith[activeBeta_ge_six (t:=t.1) hv.U_ge])).trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) (activeBeta_ge_six (t:=t.1) hv.U_ge)))
 have ti (t:Fin T):st_B (fun l=>u l t) U:=by
  dsimp[u];split_ifs with ht
  . simp_rw[st_k hK E s t.2.le];exact ((st_j E (t:=t.1) t.2.le (st_i hK E hb t.1)).const_mul a).add ((st_j E (st_ht t.2) (h8 (epochOf (t.1+1)))).const_mul _)
  . exact st_R _
 have ts:∑t:Fin T,∫l,u l t ∂U<=a*st_M hK E s T+e*st_S E s*log T+(Tepoch (m-1):ℝ)*(7*sqrt K/6):=by
  let m0:=Tepoch (m-1);let K0:=7*sqrt K/6;let F (n:ℕ):=if m0<=n then e*st_S E s*(1/((n+1:ℕ):ℝ)) else K0;have s1:∑t:Fin T,∫l,u l t ∂U<=a*st_M hK E s T+∑t:Fin T,F t.1:=by
   rw[st_M,expIntRegret_eq_sum hK E hb T,mul_sum,<-sum_add_distrib];refine st_J fun t _=>?_;dsimp[u,F];split_ifs with ht
   . have hk:=st_x ht;have b1:=st_i hK E hb t.1;have b2:=h8 (epochOf (t.1+1));simp_rw[st_k hK E s t.2.le];rw[integral_add ((st_j E (t:=t.1) t.2.le b1).const_mul a) ((st_j E (st_ht t.2) b2).const_mul _),integral_const_mul,integral_const_mul,st_K' E t.2.le _ b1.aestronglyMeasurable,st_K' E (st_ht t.2) _ b2.aestronglyMeasurable];refine add_le_add_left ?_ _;set k:=epochOf (t.1+1);have hs:=st_Sn E hb;exact (st_z (lemma9_badEvent_prob hK E (hm.trans hk)) (by positivity)).trans
      ((show _=(49*(st_L (Tepoch k)^2*((2:ℝ)⁻¹^k+K*exp (-0.15*Mprev K k))))*(st_S E s*(1/((t.1+1:ℕ):ℝ))) by ring).trans_le
       ((st_H (by linarith only[(hp k hk).2.2.2.2.2.2.2]:_<=e) (by positivity)).trans_eq (by ring)))
   . rw[st_lc];exact le_add_of_nonneg_left (st_mn (by linarith) (integral_nonneg fun l0=>detExpect_nonneg _ _ _ fun p=>st_n hK E hb t.1 l0 p))
  have lt:m0<T:=(Tepoch_strictMono (by omega)).trans hT;have p1:1<=m0:=by dsimp[m0];rw[Tepoch_pos (by omega)];exact Nat.one_le_two_pow
  have s':∑t:Fin T,F t.1<=e*st_S E s*log T+m0*K0:=by
   rw[Fin.sum_univ_eq_sum_range F,<-sum_range_add_sum_Ico _ lt.le,
    st_h rfl fun t ht=>if_neg (by have:=mem_range.mp ht;omega),sum_const,card_range,nsmul_eq_mul,
    st_h rfl fun t ht=>if_pos (mem_Ico.mp ht).1,<-mul_sum,
    show ∑t∈Ico m0 T,(1/((t+1:ℕ):ℝ))=∑r∈Ico (m0+1) (T+1),(1/(r:ℝ)) by simpa using sum_Ico_add' (fun r:ℕ=>(1:ℝ)/r) m0 T 1]
   have h1:=harmonic_Ico_le_log (by omega:2<=m0+1) (by omega:m0+1<=T+1);rw[show T+1-1=T by omega,show m0+1-1=m0 by omega] at h1;have h2:∑r∈Ico (m0+1) (T+1),(1:ℝ)/r<=log T:=by linarith only[h1,log_nonneg (st_n1 p1)]
   linarith only[st_z h2 (st_mn he.le (st_Sn E hb))]
  dsimp[m0,K0] at s';linarith only[s1,s']
 have hf l:∑t,f l t<=(A l+B l)+C l:=by
  have pt x:=(lemma2_ftrl_pathwise hK t1 (st_o l x) (compQ_pos hK t1 s) (compQ_sum_one hK t1 s)).trans
   (add_le_add (add_le_add (psiLB_compQ_stoch_le hK hm hT s (st_ag hK (st_C hK (T-1) (st_o l (st_a x (Nat.sub_le T 1))))).2.2.2.1 (fun i=>by have h:=(st_ag hK (st_C hK (T-1) (st_o l (st_a x (Nat.sub_le T 1))))).2.2.2.2 i;rwa[Nat.sub_add_cancel t1] at h))
    (lemma7_penTs_pathwise hK t2 (st_o l x) s (E.gap s) (fun i hi=>hb i (st_v.mp hi).1) hd hl he)) le_rfl)
  dsimp[f,g,p,u,A,B,C];unfold st_E;rw[<-detExpect_sum];exact ((detExpect_mono (st_P hK) _ _ pt).trans_eq (by simp only[detExpect_add,detExpect_const,detExpect_sum,detExpect_smul];rfl)).trans (add_le_add_left (st_J fun t _=>sp l t) _)
 have hg i:st_B (fun l=>g l i) U:=st_d hK E le_rfl (C:=cCap K hK (epochOf T))
  (fun x=>by convert ((measurable_runState_fields hK T).2.2.2.2 i).comp (measurable_finObsHistory (T:=T) x) using 1;ext l;exact (congrFun (runState_gamma_eq_activeGamma_pred hK t1 (st_o l x)) i).symm)
  (fun l x=>by have h:=st_ag hK (st_C hK (T-1) (st_o l (st_a x (Nat.sub_le T 1))));rw[abs_of_nonneg (h.2.2.2.1 i)];have h':=h.2.2.2.2 i;rwa[Nat.sub_add_cancel t1] at h')
 have hi t:st_B (fun l=>f l t) U:=by dsimp[f];simp_rw[st_f hK q t];exact st_d hK E t.2.le (C:=2) (fun p=>st_X _ fun i _=>(measurable_clamp01.comp ((st_8 i).comp (st_8 t))).mul ((st_y hK E t.2.le p i).sub st_T)) (fun l p=>st_2 t1 s (st_C hK t.1 _) fun _=>clamp01_mem _)
 have r1:st_B A U:=(st_R _).add (st_gf _ fun i _=>(hg i).const_mul _);have r2:st_B B U:=((integrable_pathIntRegret hK E hb T).const_mul e).add (st_R _);have r3:st_B C U:=st_gf _ fun t _=>ti t;have r4:st_B (fun l=>A l+B l) U:=r1.add r2;have h1:=integral_mono (st_gf _ fun t _=>hi t) (r4.add r3) hf;dsimp[Pi.add_apply] at h1;rw[st_fs _ fun t _=>hi t,integral_add r4 r3,integral_add r1 r2] at h1;dsimp[A,B,C] at h1
 rw[integral_add (st_R _) (st_gf _ fun i _=>(hg i).const_mul _),st_lc,st_fs _ fun i _=>(hg i).const_mul _,
  integral_add ((integrable_pathIntRegret hK E hb T).const_mul e) (st_R _),st_lc,integral_const_mul,st_fs _ fun t _=>ti t] at h1
 simp_rw[integral_const_mul] at h1;have lL:0<=L:=log_nonneg (by have:=st_n2 hK;have:=st_n1 t1;nlinarith);have e':=(st_J (s:=st_I s) fun i hi=>st_z (hG T t1 i hi) lL).trans_eq (by rw[<-mul_sum,mul_comm]);change _<=1+_+(e*expIntRegret hK E s T+c)+_ at h1;dsimp[f,g,c,L,U,st_M,st_Z,st_S,st_I,st_L] at h1 e' ts;linarith only[expIntRegret_sub_one_le_ftrl hK t1 E hb,h1,e',ts]
theorem theorem1_stochastic_log {K:ℕ} (hK:2<=K) (E:StochEnv K) {iStar:Fin K} (hbest:HasUniqueBestArm E iStar):∃C:ℝ,∀T:ℕ,2<=T->stochPseudoRegret hK (policyPi K hK) E T<=C*log (T:ℝ):=by
 revert iStar hbest;intro s hb;obtain ⟨d,hd,l⟩:=st_D hK E hb;obtain ⟨m,H,M⟩:=exists_m2 hK hd st_v2;obtain ⟨n1,a1⟩:=st_t tendsto_invLogLogSum_div_log st_4 one_pos;obtain ⟨n2,a2⟩:=st_t tendsto_loglog_sq_div_log (fun _=>sq_nonneg _) one_pos;let g:Fin K->ℝ:=fun i=>6+1/(4*E.gap s i);set K0:=max (Tepoch m+1) (max n1 (max n2 K));let G:=∑i∈st_I s,g i;let S:=st_S E s;let c:=st_c K m;let B:=2*G+(1/20)*S+c/log 2+10*S+160*K/d;let C:=max (50*sqrt ((K:ℝ)*K0)/log 2) (B/0.34+(1/log 2+4));refine ⟨C,fun T hT=>?_⟩;have h2:log 2<=log T:=st_Q (by norm_num) (st_n2 hT);have hp:=st_l2.trans_le h2;let L:=log (T:ℝ);by_cases bg:K0<=T
 . have hm:=stoch_master_bound hK E hb hd l st_v2 (by norm_num:(1:ℝ)/4<=0.61) H M
    (fun k hk t eq v s0 h4 gi0 i hi=>by
     have pk:=M k hk;have h6:6<=k:=(st_m6 hK).trans (H.trans hk);set z:=epsSeq (t+1);have e1:99/100<=1-z:=by linarith only[(st_7 h6 eq).trans (pk.2.2.2.2.2.1.trans (min_le_right _ _))]
     have X:chiBound hK z v<=0.127:=max_le
      (sup'_le _ _ fun j _=>(st_l (by nlinarith only[e1,h4 j])).mpr (by nlinarith only[e1,h4 j]))
      (sup'_le _ _ fun a _=>sup'_le _ _ fun b _=>st_6 (st_O (h4 a)) (st_O (h4 b)) (by linarith only[e1]) (by norm_num) (by have o1:16<=v a*v b:=(by nlinarith only[h4 a,h4 b]);have o2:1/4<=(4*(1-z)*0.127)^2:=(by nlinarith only[e1]);nlinarith only[o1,o2]))
     have pf:=(st_l (by linarith only[e1]:0<8*(1-z))).mpr (by linarith only[X,e1]:1+chiBound hK z v<=0.143*(8*(1-z)));set gi:=v i;set gs:=v s;set D:=E.gap s i;have dp:=hb i (st_v.mp hi).1;have gp:=st_O (h4 i);have gsp:=st_O (h4 s);have gs0:400<=gs*D:=((div_lt_iff₀ dp).mp (((div_le_div_iff₀ dp (by positivity)).mpr (by linarith only[l i hi]):400/D<=1/((1/20:ℝ)^2*d)).trans_lt (by rw[s0,pk.1];exact pk.2.2.1))).le;by_cases bg2:1/16<=D
     . linarith only[st_mm pf (add_le_add ((st_l gp).mpr (by linarith only[h4 i]):1/gi<=1/4) (st_6 gp gsp (by norm_num) (by norm_num) (by nlinarith only[h4 i,show 400<=gs by nlinarith only[gs0,st_g E s i,h4 s]]):1/(2*sqrt (gi*gs))<=1/80)) (by positivity) (by norm_num),bg2]
     . have gm:1<=gi*(4.2*D):=(st_l (by linarith only[dp])).mp (((st_od (by linarith only[dp,st_s0 (K:=K) k]) (by linarith only[pk.2.2.2.2.2.2.1.trans (st_z (l i hi) (by norm_num))])).trans (le_max_right _ _)).trans (gi0 i hi))
       have i2:=st_6 gp gsp (c:=2) (d:=(2.1/40)*D) (by norm_num) (by positivity) (by
        have pr:400<=4.2*D^2*(gi*gs):=(one_mul 400).symm.trans_le ((st_mm gm gs0 (by norm_num) (by positivity)).trans_eq (by ring))
        nlinarith only[pr,sq_nonneg D,mul_pos gp gsp])
       exact (st_mm pf (by linarith only[((st_l gp).mpr (by linarith only[gm]):1/gi<=4.2*D),i2]:1/gi+1/(2*sqrt (gi*gs))<=(4.2+2.1/40)*D) (by positivity) (by norm_num)).trans (by linarith only[dp]))
    (fun T hT i hi=>(lemma10_expected_gamma hK hT E (hb i (st_v.mp hi).1)).1) (T:=T) (by omega)
   have hk:log ((K:ℝ)*T)<=2*L:=by simpa[log_pow] using st_Q (by positivity) (show (K:ℝ)*T<=(T:ℝ)^2 by have:=st_Y (show K<=T by omega);nlinarith)
   have hg:0<=G:=st_0 fun i hi=>by have:=hb i (st_v.mp hi).1;dsimp[g];positivity
   have hs:=st_Sn E hb;have hc:c<=(c/log 2)*L:=by rw[div_mul_eq_mul_div,le_div_iff₀ st_l2];nlinarith[show 0<=c by positivity]
   have h1:1<=(1/log 2)*L:=by rw[one_div_mul_eq_div,one_le_div st_l2];exact h2
   have hq:2*sqrt (log ((T:ℝ)+1))<=4*L:=by linarith[(sqrt_le_sqrt (st_3 hT)).trans (by rw[sqrt_le_left (by linarith)];nlinarith[log_two_gt,h2]:sqrt (2*L)<=2*L)]
   have hr:st_M hK E s T<=(B/0.34)*L:=by
    rw[show 1-(0.61:ℝ)-1/20=0.34 by norm_num] at hm;have b1:st_Z T/(2*(1/20:ℝ))*S<=10*S*L:=by rw[show st_Z T/(2*(1/20:ℝ))=10*st_Z T by ring];nlinarith only[a1 T (by omega) hT,hs]
    have b2:8*K*st_L T^2/((1/20:ℝ)*d)<=(160*K/d)*L:=(by ring:_=(160*K/d)*st_L T^2).trans_le (st_z (by linarith only[a2 T (by omega) hT]) (by positivity));have hM:0.34*st_M hK E s T<=B*L:=by change 0.34*st_M hK E s T<=G*log ((K:ℝ)*T)+((1/20)*S)*L+(c+st_Z T/(2*(1/20))*S+8*K*st_L T^2/((1/20)*d)) at hm;dsimp[B];linarith only[hm,show G*log ((K:ℝ)*T)<=2*G*L by nlinarith only[hk,hg],b1,b2,hc]
    rw[div_mul_eq_mul_div,le_div_iff₀ (by norm_num:(0:ℝ)<0.34)];linarith only[hM]
   have hC:B/0.34+(1/log 2+4)<=C:=le_max_right _ _;linarith only[stochPseudoRegret_le_expIntRegret hK E hb T,hr,h1,hq,st_H hC hp.le]
 . push_neg at bg;have h0:50*sqrt ((K:ℝ)*K0)/log 2<=C:=le_max_left _ _;have h1:=st_H h0 st_l2.le;rw[div_mul_cancel₀ _ st_l2.ne'] at h1;exact (theorem1_adversarial_any hK (stochAsRandAdv E) T (by omega)).trans ((st_z (sqrt_le_sqrt (st_z (st_Y bg.le) (Nat.cast_nonneg K))) (by norm_num)).trans (h1.trans (st_z h2 (le_trans (by positivity) h0))))
theorem theorem1_small_gap_quantitative {K:ℕ} (hK:2<=K) (E:StochEnv K) {iStar:Fin K} (hbest:HasUniqueBestArm E iStar) {δ:ℝ} (hδ_pos:0<δ) (hδ_le:δ<=1/20) (hgap_le:∀i∈univ.erase iStar,E.gap iStar i<=δ):limsup (fun T:ℕ=>stochPseudoRegret hK (policyPi K hK) E T/log (T:ℝ)) atTop<=((1/4+(2:ℝ)^(1-1/(4*δ)))/(1/2-2*δ))*∑i∈univ.erase iStar,(1/E.gap iStar i):=by
 revert iStar hbest δ hδ_pos hδ_le hgap_le;intro s hb z hz z2 g0;obtain ⟨d,hd,l⟩:=st_D hK E hb;let S:=st_S E s;let c:=1/4+(2:ℝ)^(1-1/(4*z));let R (T:ℕ):=st_sr hK (st_P hK) E T/log T;have hs:=st_Sn E hb;have hf (e:ℝ) (he:0<e) (e2:e<=1/20):limsup R atTop<=((c+e)/(1/2-2*z-4*e))*S:=by
  obtain ⟨m,H,M⟩:=exists_m2 hK hd he;let D:=1/2-2*z-4*e;have hD:0<D:=by dsimp[D];linarith only[z2,e2]
  have hc:=isCoboundedUnder_le_of_eventually_le atTop (x:=0) (f:=R)
   (by filter_upwards[st_ea 2] with T hT;exact st_9 (stochPseudoRegret_nonneg hK _ E T hb) (st_K hT).le)
  refine le_of_forall_pos_le_add fun u hu=>limsup_le_of_le hc ?_
  let C:=st_c K m;let A:=c*S;let w:=(u/4)*D;have hw:0<w:=(by positivity);set q:=20/u;obtain ⟨n1,a1⟩:=st_t tendsto_invLogLogSum_div_log st_4 (by positivity:0<w*(2*e)/(S+1));obtain ⟨n2,a2⟩:=st_t tendsto_loglog_sq_div_log (fun _=>sq_nonneg _) (by positivity:0<w*(e*d)/(8*K));obtain ⟨n3,a3⟩:=st_5 ((A*log K+C)/w+1);obtain ⟨n4,a4⟩:=st_5 (max 1 (q^2))
  filter_upwards[st_ea (max (Tepoch m+1) (max n1 (max n2 (max n3 (max n4 4)))))] with T hT
  have hp:=st_K (by omega:2<=T);let L:=log (T:ℝ);have hm:=stoch_master_bound hK E hb hd l he (α:=1/2+2*z+3*e) (by linarith only[hz,he]) H M
   (fun k hk t eq g s0 h4 gi0 i hi=>by
    have pk:=M k hk;have h6:6<=k:=(st_m6 hK).trans (H.trans hk);set t0:=epsSeq (t+1);have et0:t0<=e:=(st_7 h6 eq).trans (pk.2.2.2.2.2.1.trans (min_le_left _ _));have p1:0<1-e:=by linarith only[e2]
    have e1:1-e<=1-t0:=by linarith only[et0]
    have t1:0<1-t0:=by linarith only[e2,e1]
    have hl j (hj:j∈st_I s):1/(4*(1+e)*E.gap s j)<=g j:=
     ((st_od (by linarith only[hb j (st_v.mp hj).1,st_s0 (K:=K) k]) (by linarith only[pk.2.2.2.2.2.2.1.trans (st_z (l j hj) he.le)])).trans (le_max_right _ _)).trans (gi0 j hj)
    have gs0:1/(e^2*d)<g s:=by rw[s0,pk.1];exact pk.2.2.1
    let B:=2.22*z+e;have bp:0<B:=by dsimp[B];linarith only[hz,he]
    have dz:=(l i hi).trans (g0 i hi);have hB j:1/(2*(1-t0)*g j)<=B:=by
     have gj:=st_O (h4 j);rw[st_l (by positivity)];dsimp[B];by_cases js:j=s
     . rw[js];nlinarith only[(div_lt_iff₀ (mul_pos (sq_pos_of_pos he) hd)).mp gs0,show e^2*d<=(2.22*z+e)*(2*(1-t0)) by nlinarith only[he,e2,hd,dz,hz,z2,e1],h4 s]
     . have dj:=hb j js;nlinarith only[(st_l (by positivity)).mp (hl j (st_v.mpr ⟨js,mem_univ j⟩)),show 4*(1+e)*E.gap s j<=(2.22*z+e)*(2*(1-t0)) by nlinarith only[he,e2,dj,g0 j (st_v.mpr ⟨js,mem_univ j⟩),hz,e1],gj]
    have X:chiBound hK t0 g<=B:=max_le (sup'_le _ _ fun j _=>hB j) (sup'_le _ _ fun a _=>sup'_le _ _ fun b _=>by
     have h1:=st_O (h4 a);have h2:=st_O (h4 b);have pr:1<=(2*(1-t0)*B)^2*(g a*g b):=(one_mul 1).symm.trans_le ((st_mm ((st_l (by positivity)).mp (hB a)) ((st_l (by positivity)).mp (hB b)) zero_le_one (by positivity)).trans_eq (by ring))
     exact st_6 h1 h2 (by positivity) bp (pr.trans (st_H (by nlinarith only[bp,t1]:(2*(1-t0)*B)^2<=(4*(1-t0)*B)^2) (mul_pos h1 h2).le)))
    set gi:=g i;set gs:=g s;set G:=E.gap s i;have dp:=hb i (st_v.mp hi).1;have gp:=st_O (h4 i);have gsp:=st_O (h4 s);have gm:=(st_l (by positivity)).mp (hl i hi);have gsm:=((div_lt_iff₀ (mul_pos (sq_pos_of_pos he) hd)).mp gs0).le.trans (st_z (st_z (l i hi) (sq_nonneg e)) gsp.le)
    have i2:=st_6 gp gsp (c:=2) (d:=1.03*e*G) (by norm_num) (by positivity) (
     ((one_mul 1).symm.trans_le ((st_mm gm gsm zero_le_one (by positivity)).trans_eq (by ring)):1<=4*(1+e)*(e^2*G^2*(gi*gs))).trans
     ((st_H (by linarith only[e2]:4*(1+e)<=(2*1.03)^2) (by positivity)).trans_eq (by ring)))
    have pf:=div_le_div₀ (by linarith only[bp]:0<=1+B) (add_le_add_left X 1) (by linarith only[p1]:0<8*(1-e)) (by linarith only[et0]:8*(1-e)<=8*(1-t0));have ha:((1+B)/(8*(1-e)))*(4+5.03*e)<=1/2+2*z+3*e:=by rw[div_mul_eq_mul_div,st_l (by linarith only[p1])];dsimp[B];nlinarith only[hz,z2,he,e2]
    exact (st_mm pf (by linarith only[((st_l gp).mpr (by linarith only[gm]):1/gi<=4*(1+e)*G),i2]:1/gi+1/(2*sqrt (gi*gs))<=(4+5.03*e)*G) (by positivity) (by positivity)).trans
     ((by ring:_=(((1+B)/(8*(1-e)))*(4+5.03*e))*G).trans_le (st_H ha dp.le)))
   (EGamma:=fun i=>c/E.gap s i) (fun T hT i hi=>(lemma10_expected_gamma hK hT E (hb i (st_v.mp hi).1)).2 (g0 i hi) z2) (T:=T) (by omega)
  rw[show 1-(1/2+2*z+3*e)-e=D by dsimp[D];ring,show ∑i∈st_I s,c/E.gap s i=A by dsimp[A,S];rw[mul_sum];exact st_h rfl fun _ _=>by ring,
   log_mul (st_np (by omega:0<K)).ne' (st_np (by omega:0<T)).ne'] at hm
  have t1:=((div_lt_iff₀' hw).mp ((lt_add_one _).trans (a3 T (by omega)))).le;have t2:=(st_H (st_dr (c:=2*e) (a1 T (by omega) (by omega)) (by positivity)) hs).trans
   ((by dsimp[S,L];field_simp[he.ne',show st_S E s+1≠0 by linarith only[hs]]:_=S/(S+1)*(w*L)).trans_le ((st_H ((div_le_one (by linarith only[hs])).mpr (by linarith only[hs])) (by positivity)).trans_eq (one_mul _)))
  have t3:8*K*st_L T^2/(e*d)<=w*L:=(st_dr (st_z (a2 T (by omega) (by omega)) (by positivity)) (by positivity)).trans_eq (by dsimp[L];field_simp[(st_np (by omega:0<K)).ne',he.ne',hd.ne']);have hx:(1+2*sqrt (log ((T:ℝ)+1)))/L<=u/4:=by have hl:=a4 T (by omega);have h1:=(le_sqrt zero_le_one hp.le).mpr (by linarith only[(le_max_left 1 (q^2)).trans_lt hl]);have hq:=(lt_sqrt (by positivity)).mpr ((le_max_right 1 (q^2)).trans_lt hl);have h2:=((sqrt_le_sqrt (st_3 (T:=T) (by omega))).trans_eq (sqrt_mul (by norm_num) _)).trans (st_H ((sqrt_le_left (by norm_num)).mpr (by norm_num):sqrt 2<=2) (st_sq _));have b0:=mul_lt_mul_of_pos_right (show 20<u*sqrt L by linarith only[(div_lt_iff₀ hu).mp hq]) (sqrt_pos.mpr hp);rw[mul_assoc,mul_self_sqrt hp.le] at b0;exact (st_l hp).mpr (by linarith only[h1,h2,b0])
  have hr:st_M hK E s T/L<=((c+e)/D)*S+3*u/4:=(st_l hp).mpr<|
   ((le_div_iff₀' hD).mpr (by
    change D*st_M hK E s T<=A*(log K+L)+(e*S)*L+(C+st_Z T/(2*e)*S+8*K*st_L T^2/(e*d)) at hm
    linarith only[hm,t1,t2,t3,show A*L+e*S*L=(c+e)*S*L by dsimp[A];ring]:D*st_M hK E s T<=((c+e)*S+3*w)*L)).trans_eq (by dsimp[w,L];field_simp[hD.ne'])
  have hg:=(st_dr (stochPseudoRegret_le_expIntRegret hK E hb T) hp.le).trans_eq (add_div _ _ _);linarith only[hg,hr,hx]
 have hl:ContinuousAt (fun e:ℝ=>((c+e)/(1/2-2*z-4*e))*S) 0:=((st_cc.add st_ci).div (st_cc.sub (st_cc.mul st_ci)) (by dsimp;linarith only[z2])).mul st_cc;exact ge_of_tendsto (by simpa using hl.tendsto.mono_left st_nw:Tendsto (fun e:ℝ=>((c+e)/(1/2-2*z-4*e))*S) st_W (nhds ((c/(1/2-2*z))*S))) (by filter_upwards[Ioo_mem_nhdsGT st_v2] with e he;exact hf e he.1 he.2.le)
theorem theorem1_small_gap_bernoulli {K:ℕ} (hK:2<=K):limsup (fun Δ:Subtype (ValidGap K)=>limsup (fun T:ℕ=>stochPseudoRegret hK (policyPi K hK) (bernoulliEnv Δ.1 Δ.2) T/log (T:ℝ)) atTop /∑i∈univ.filter (fun i:Fin K=>0<Δ.1 i),(1/Δ.1 i)) (comap (fun Δ:Subtype (ValidGap K)=>‖Δ.1‖) (nhdsWithin 0 (Set.Ioi 0)))<=1/2:=by
 let F:=comap (fun v:st_V K=>‖v.1‖) st_W;let B (v:st_V K):=bernoulliEnv v.1 v.2;let S (v:st_V K):=∑i∈univ.filter (fun i:Fin K=>0<v.1 i),(1/v.1 i);let L (v:st_V K):=limsup (fun T:ℕ=>st_sr hK (st_P hK) (B v) T/log T) atTop
 haveI:F.NeBot:=comap_neBot_iff.mpr fun s hs=>by
  obtain ⟨r,hrp,hr⟩:=Metric.mem_nhdsWithin_iff.mp hs;let j:Fin K:=⟨0,by omega⟩;let c:=min (r/2) (1/4);have h1:0<c:=lt_min (by linarith) (by norm_num);let v:Fin K->ℝ:=fun i=>if i=j then 0 else c;have hn:‖v‖=c:=le_antisymm ((pi_norm_le_iff_of_nonneg h1.le).mpr fun i=>by dsimp[v];split_ifs<;>simp[h1.le,abs_of_pos h1])
   (by simpa[v,j,abs_of_pos h1,Fin.ext_iff] using norm_le_pi_norm v ⟨1,by omega⟩)
  exact ⟨⟨v,⟨j,by simp[v],fun i hi=>by dsimp[v];rw[if_neg hi];exact ⟨h1,by linarith[min_le_right (r/2) (1/4)]⟩⟩⟩,hr ⟨by rw[Metric.mem_ball,dist_eq,sub_zero,hn,abs_of_pos h1];exact (min_le_left _ _).trans_lt (by linarith),by rw[Set.mem_Ioi,hn];exact h1⟩⟩
 have hc:=isCoboundedUnder_le_of_eventually_le F (x:=0) (f:=fun v=>L v/S v) (Eventually.of_forall fun v=>by
  rcases v.2 with ⟨s,h0,ho⟩;have hb:=bernoulliEnv_uniqueBestArm v.1 v.2 h0 ho;obtain ⟨C,hC⟩:=theorem1_stochastic_log hK (B v) hb;refine st_9 (le_limsup_of_le ⟨C,eventually_map.mpr (by filter_upwards[st_ea 2] with T hT;exact (st_l (st_K hT)).mpr (hC T hT))⟩ fun b hf=>?_) (st_0 fun i hi=>st_9 zero_le_one (mem_filter.mp hi).2.le)
  obtain ⟨T,h2,h3⟩:=(hf.and (st_ea 2)).exists;exact (st_9 (stochPseudoRegret_nonneg hK _ _ T hb) (st_K h3).le).trans h2)
 have hl:Tendsto (fun z:ℝ=>(1/4+(2:ℝ)^(1-1/(4*z)))/(1/2-2*z)) st_W (nhds (1/2)):=by
  have h4:Tendsto (fun z:ℝ=>4*z) st_W st_W:=tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using (st_cc.mul st_ci:ContinuousAt (fun z:ℝ=>4*z) 0).tendsto.mono_left st_nw) (by filter_upwards[self_mem_nhdsWithin] with z (hz:0<z);exact mul_pos (by norm_num) hz);have hp:Tendsto (fun z:ℝ=>(2:ℝ)^(1-1/(4*z))) st_W (nhds 0):=(tendsto_exp_atBot.comp ((tendsto_atBot_add_const_left _ (1:ℝ) (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp h4))).const_mul_atBot st_l2)).congr fun z=>by dsimp;rw[rpow_def_of_pos two_pos,sub_eq_add_neg,one_div]
  have hd:Tendsto (fun z:ℝ=>(1/2:ℝ)-2*z) st_W (nhds (1/2)):=by simpa using (st_cc.sub (st_cc.mul st_ci):ContinuousAt (fun z:ℝ=>(1/2:ℝ)-2*z) 0).tendsto.mono_left st_nw
  have h:=(by simpa using tendsto_const_nhds.add hp:Tendsto (fun z:ℝ=>1/4+(2:ℝ)^(1-1/(4*z))) st_W (nhds (1/4))).div hd (by norm_num);rwa[show (1/4:ℝ)/(1/2)=1/2 by norm_num] at h
 refine le_of_forall_pos_le_add fun u hu=>limsup_le_of_le hc (eventually_comap.mpr ?_)
 filter_upwards[Ioo_mem_nhdsGT st_v2,hl.eventually (gt_mem_nhds (by linarith:(1/2:ℝ)<1/2+u))] with z z1 z2 v he
 rcases v.2 with ⟨s,h0,ho⟩;have hb:=bernoulliEnv_uniqueBestArm v.1 v.2 h0 ho;have hq:=theorem1_small_gap_quantitative hK (B v) hb z1.1 z1.2.le fun i _=>by rw[bernoulliEnv_gap v.1 v.2 h0 i,<-he];exact (le_abs_self _).trans (norm_le_pi_norm v.1 i)
 have hf:univ.filter (fun i:Fin K=>0<v.1 i)=st_I s:=by ext i;simp;exact ⟨fun h=>by rintro rfl;linarith,fun h=>(ho i h).1⟩
 rw[show ∑i∈univ.erase s,(1/(B v).gap s i)=S v by dsimp[S];rw[hf];exact st_h rfl fun i _=>by rw[bernoulliEnv_gap v.1 v.2 h0 i]] at hq;have hP:0<S v:=by dsimp[S];rw[hf];exact sum_pos (fun i hi=>div_pos one_pos (ho i (st_v.mp hi).1).1) (st_N hK s)
 rw[st_l hP];exact hq.trans (st_H z2.le hP.le)
def AdversarialRobustSpec (K:ℕ) (hK:2<=K) (P:BanditPolicy K):Prop:=∀(Ω:Type) [MeasurableSpace Ω] (R:RandAdversary K Ω) (T:ℕ),1<=T->advPseudoRegret hK P R T<=50*sqrt ((K:ℝ)*(T:ℝ))
def StochasticLogSpec (K:ℕ) (hK:2<=K) (P:BanditPolicy K):Prop:=∀(E:StochEnv K) (iStar:Fin K),HasUniqueBestArm E iStar->∃C:ℝ,∀T:ℕ,2<=T->stochPseudoRegret hK P E T<=C*log (T:ℝ)
def SmallGapBernoulliSpec (K:ℕ) (hK:2<=K) (P:BanditPolicy K):Prop:=limsup (fun Δ:Subtype (ValidGap K)=>limsup (fun T:ℕ=>stochPseudoRegret hK P (bernoulliEnv Δ.1 Δ.2) T/log (T:ℝ)) atTop /∑i∈univ.filter (fun i:Fin K=>0<Δ.1 i),(1/Δ.1 i)) (comap (fun Δ:Subtype (ValidGap K)=>‖Δ.1‖) (nhdsWithin 0 (Set.Ioi 0)))<=1/2
def MainTheoremSpec:Prop:=∀(K:ℕ) (hK:2<=K),∃P:BanditPolicy K,AdversarialRobustSpec K hK P/\StochasticLogSpec K hK P/\SmallGapBernoulliSpec K hK P
theorem main_theorem:MainTheoremSpec:=fun K hK=>⟨policyPi K hK,fun _ _ R T hT=>theorem1_adversarial_any hK R T hT,fun E _ h=>theorem1_stochastic_log hK E h,theorem1_small_gap_bernoulli hK⟩
def PolicyPiAdversarialSpec:Prop:=∀(K:ℕ) (hK:2<=K),AdversarialRobustSpec K hK (policyPi K hK)
theorem policyPi_adversarial:PolicyPiAdversarialSpec:=fun _ hK _ _ R T hT=>theorem1_adversarial_any hK R T hT
def PolicyPiStochasticLogSpec:Prop:=∀(K:ℕ) (hK:2<=K),StochasticLogSpec K hK (policyPi K hK)
theorem policyPi_stochastic_log:PolicyPiStochasticLogSpec:=fun _ hK E _ h=>theorem1_stochastic_log hK E h
def PolicyPiSmallGapBernoulliSpec:Prop:=∀(K:ℕ) (hK:2<=K),SmallGapBernoulliSpec K hK (policyPi K hK)
theorem policyPi_small_gap_bernoulli:PolicyPiSmallGapBernoulliSpec:=fun _ hK=>theorem1_small_gap_bernoulli hK
end
end
end FrontierRL.FRL429
example : FrontierRL.FRL429.PolicyPiAdversarialSpec := FrontierRL.FRL429.policyPi_adversarial
example : FrontierRL.FRL429.PolicyPiStochasticLogSpec := FrontierRL.FRL429.policyPi_stochastic_log
example : FrontierRL.FRL429.PolicyPiSmallGapBernoulliSpec := FrontierRL.FRL429.policyPi_small_gap_bernoulli
example : FrontierRL.FRL429.MainTheoremSpec := FrontierRL.FRL429.main_theorem
#print axioms FrontierRL.FRL429.policyPi_adversarial
#print axioms FrontierRL.FRL429.policyPi_stochastic_log
#print axioms FrontierRL.FRL429.policyPi_small_gap_bernoulli
#print axioms FrontierRL.FRL429.main_theorem
