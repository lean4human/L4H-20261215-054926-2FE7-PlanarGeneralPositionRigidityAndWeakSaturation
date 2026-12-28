import Target

def inGeneralPosition {n d : ℕ} (p : Fin n → Fin d → ℝ) :=
  ∀ S : Finset (Fin n), S.card ≤ d + 1 → AffineIndependent ℝ (fun i : ↥S => p i.val)

def highConnectivity {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) :=
  ∀ S A B : Finset (Fin n), S.card ≤ d → A.Nonempty → B.Nonempty →
    Disjoint A B → A ∪ B = Finset.univ \ S →
    ∃ u ∈ A, ∃ v ∈ B, G.Adj u v


noncomputable section
namespace OrthoRep
open Matrix Set Filter Topology
variable {k n : ℕ}

lemma transport {I : Type} [Fintype I] (A : Matrix I (Fin k) ℝ)
    (li : LinearIndependent ℝ A.row) (v : Fin k → ℝ) (hv : A *ᵥ v = 0) :
    ∃ f : Matrix I (Fin k) ℝ → Fin k → ℝ, Continuous f ∧ f A = v ∧
      ∀ B, B *ᵥ f B = 0 := by
  classical
  obtain ⟨R,hR⟩ := mulVec_surjective_iff_exists_right_inverse.mp li.mulVec_surjective
  refine ⟨fun B => (B * R).det • v - R *ᵥ ((B * R).adjugate *ᵥ (B *ᵥ v)), ?_, ?_, ?_⟩
  · have hc : Continuous (fun B : Matrix I (Fin k) ℝ => B * R) :=
      continuous_id.matrix_mul continuous_const
    exact (hc.matrix_det.smul continuous_const).sub
      (continuous_const.matrix_mulVec (hc.matrix_adjugate.matrix_mulVec
        (continuous_id.matrix_mulVec continuous_const)))
  · simp [hR,hv]
  · intro B
    rw [mulVec_sub, mulVec_smul, mulVec_mulVec _ B R, mulVec_mulVec, mul_adjugate,
      smul_mulVec, one_mulVec, sub_self]

abbrev Rep (n k : ℕ) := Fin n → Fin k → ℝ

def Free (S : Finset (Fin n)) (p : Rep n k) : Prop :=
  LinearIndependent ℝ (fun i : S => p i)

def Full (S : Finset (Fin n)) (p : Rep n k) : Prop :=
  ∀ T : Finset (Fin n), T ⊆ S → T.card ≤ k → Free T p

def Orth (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (p : Rep n k) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬G.Adj i j → p i ⬝ᵥ p j = 0

lemma full_open (S : Finset (Fin n)) : IsOpen {p : Rep n k | Full S p} := by
  simp only [Full, Free, ofPred_forall]
  refine isOpen_iInter_of_finite fun T => isOpen_iInter_of_finite fun _ =>
    isOpen_iInter_of_finite fun _ => ?_
  exact (isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := Fin k → ℝ) (ι := ↥T)).preimage
    (show Continuous (fun p : Rep n k => fun i : T => p i) by fun_prop)

lemma Full.mono {S T : Finset (Fin n)} {p : Rep n k} (h : Full S p) (e : T ⊆ S) :
    Full T p := fun U hu => h U (hu.trans e)

lemma Orth.mono {S T : Finset (Fin n)} {p : Rep n k} {G : SimpleGraph (Fin n)}
    (h : Orth G S p) (e : T ⊆ S) : Orth G T p :=
  fun i hi j hj => h i (e hi) j (e hj)

end OrthoRep


namespace OrthoRep
open Matrix Finset
variable {k n : ℕ} {S : Finset (Fin n)} {x y : Fin n} {p q : Rep n k}
  {G : SimpleGraph (Fin n)}

lemma Full.congr (h : Full S p) (e : ∀ i ∈ S, p i = q i) : Full S q := by
  intro T ht hc
  have eq : (fun i : T => q i) = fun i : T => p i :=
    funext fun i => (e i (ht i.property)).symm
  unfold Free
  rw [eq]
  exact h T ht hc

lemma patch (h : Orth G (S.erase x) p) (v : Fin k → ℝ)
    (e : ∀ i ∈ S.erase x, ¬G.Adj x i → p i ⬝ᵥ v = 0) :
    Orth G S (Function.update p x v) := by
  intro i hi j hj ne na
  by_cases a : i = x
  · subst i
    rw [Function.update_self, Function.update_of_ne ne.symm, dotProduct_comm]
    exact e _ (mem_erase.mpr ⟨ne.symm,hj⟩) na
  by_cases b : j = x
  · subst j
    rw [Function.update_self, Function.update_of_ne ne]
    exact e _ (mem_erase.mpr ⟨ne,hi⟩) (fun l => na l.symm)
  rw [Function.update_of_ne a, Function.update_of_ne b]
  exact h _ (mem_erase.mpr ⟨a,hi⟩) _ (mem_erase.mpr ⟨b,hj⟩) ne na

def Linked (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin n), k < S.card → ∀ U : Finset (Fin n), U ⊆ S → U.Nonempty →
    U ≠ S → ∃ i ∈ U, ∃ j ∈ S, j ∉ U ∧ G.Adj i j

lemma restore (conn : Linked G k) (hp : Orth G S p) (hx : x ∈ S) (edge : G.Adj x y)
    (hf : Full (S.erase y) p) :
    ∃ f : Rep n k → Rep n k, Continuous f ∧ f p = p ∧
      ∀ q, Orth G (S.erase x) q → Orth G S (f q) ∧ ∀ i ∈ S.erase x, q i = f q i := by
  classical
  let T := (S.erase x).filter fun i => ¬G.Adj x i
  have ht : T ⊆ S.erase y := by
    intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨fun l => b (l.symm ▸ edge),(mem_erase.mp a).2⟩
  have hc : T.card ≤ k := by
    by_contra! hk
    obtain ⟨i,hi,j,hj,_,adj⟩ := conn (insert x T)
      (hk.trans_le (card_le_card (subset_insert _ _))) {x}
      (singleton_subset_iff.mpr (mem_insert_self _ _)) (singleton_nonempty x) (by
        obtain ⟨u,hu⟩ := card_pos.mp (Nat.zero_lt_of_lt hk)
        intro he
        have eq := mem_singleton.mp (show u ∈ ({x} : Finset (Fin n)) from
          he.symm ▸ mem_insert_of_mem hu)
        exact (mem_erase.mp (mem_filter.mp hu).1).1 eq)
    rw [mem_singleton] at hi
    subst i
    rcases mem_insert.mp hj with eq|hm
    · exact adj.ne eq.symm
    exact (mem_filter.mp hm).2 adj
  let A : Rep n k → Matrix T (Fin k) ℝ := fun r => Matrix.of fun i => r i
  have zero : A p *ᵥ p x = 0 := by
    ext i
    obtain ⟨a,b⟩ := mem_filter.mp i.property
    obtain ⟨c,d⟩ := mem_erase.mp a
    exact hp _ d _ hx c (fun l => b l.symm)
  obtain ⟨g,cg,eg,hg⟩ := transport (A p) (hf T ht hc) _ zero
  refine ⟨fun r => Function.update r x (g (A r)), ?_, ?_, ?_⟩
  · have ca : Continuous A := continuous_matrix fun i j =>
      (continuous_apply j).comp (continuous_apply (i : Fin n))
    apply continuous_pi
    intro i
    by_cases e : i = x
    · subst i
      simp only [Function.update_self]
      exact cg.comp ca
    simp only [Function.update_of_ne e]
    exact continuous_apply _
  · simp only [eg,Function.update_eq_self]
  · intro r hr
    refine ⟨patch hr _ fun i hi ha => ?_,fun i hi =>
      (Function.update_of_ne (mem_erase.mp hi).1 _ _).symm⟩
    exact congrFun (hg (A r)) (⟨i,mem_filter.mpr ⟨hi,ha⟩⟩ : T)
end OrthoRep

namespace OrthoRep
open Finset
variable {k n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}

def Improve (G : SimpleGraph (Fin n)) (k : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ p : Rep n k, Orth G S p → Full (S.erase x) p →
    ∀ U : Set (Rep n k), IsOpen U → p ∈ U → ∃ q ∈ U, Orth G S q ∧ Full S q

def Possible (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (U : Set (Rep n k))
    (x : Fin n) : Prop := ∃ p ∈ U, Orth G S p ∧ Full (S.erase x) p

lemma swap (conn : Linked G k) (ih : ∀ x ∈ S, Improve G k (S.erase x))
    {U : Set (Rep n k)} (hu : IsOpen U) {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S)
    (e : G.Adj x y) (a : Possible G S U y) : Possible G S U x := by
  obtain ⟨p,hp,hg,hf⟩ := a
  obtain ⟨f,hc,fp,fix⟩ := restore conn hg hx e hf
  obtain ⟨q,hq,gq,fq⟩ := ih x hx y (mem_erase.mpr ⟨e.ne.symm,hy⟩) p
    (hg.mono (erase_subset _ _)) (by
      rw [erase_right_comm]
      exact hf.mono (erase_subset _ _)) _ (hu.preimage hc) (by
        change f p ∈ U
        rwa [fp])
  exact ⟨f q,hq,(fix q gq).1,fq.congr (fix q gq).2⟩

lemma spread (conn : Linked G k) (ih : ∀ x ∈ S, Improve G k (S.erase x))
    (big : k < S.card) {U : Set (Rep n k)} (hu : IsOpen U)
    {y : Fin n} (hy : y ∈ S) (a : Possible G S U y) :
    ∀ x ∈ S, Possible G S U x := by
  classical
  let A := S.filter (Possible G S U)
  have he : A = S := by
    by_contra ne
    obtain ⟨i,hi,j,hj,b,e⟩ := conn S big A (filter_subset _ _)
      ⟨y,mem_filter.mpr ⟨hy,a⟩⟩ ne
    exact b (mem_filter.mpr ⟨hj,swap conn ih hu hj (mem_filter.mp hi).1 e.symm
      (mem_filter.mp hi).2⟩)
  intro x hx
  exact (mem_filter.mp (show x ∈ A from he.symm ▸ hx)).2

end OrthoRep

namespace OrthoRep
open Matrix Finset Submodule Filter Topology
variable {k n : ℕ} {S : Finset (Fin n)} {G : SimpleGraph (Fin n)} {p : Rep n k}

lemma free_full (h : Free S p) : Full S p := by
  intro T ht _
  exact LinearIndepOn.mono (show LinearIndepOn ℝ p (S : Set (Fin n)) from h)
    (show (T : Set (Fin n)) ⊆ S from ht)

lemma normal (p : Rep n k) (T : Finset (Fin n)) (ht : T.card < k) :
    ∃ u : Fin k → ℝ, (∀ i ∈ T, p i ⬝ᵥ u = 0) ∧
      u ∉ span ℝ (p '' (T : Set (Fin n))) := by
  let A : Matrix T (Fin k) ℝ := Matrix.of fun i => p i
  obtain ⟨u,hu,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin) (by simpa using ht))
  have e : A *ᵥ u = 0 := hu
  have h : ∀ i ∈ T, p i ⬝ᵥ u = 0 := fun i hi => congrFun e (⟨i,hi⟩ : T)
  refine ⟨u,h,fun he => ne (dotProduct_self_eq_zero.mp ?_)⟩
  suffices aux : ∀ v ∈ span ℝ (p '' (T : Set (Fin n))), v ⬝ᵥ u = 0 from aux u he
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,hi,rfl⟩ := hv
    exact h i hi
  | zero => exact zero_dotProduct _
  | add x y _ _ ih jh => rw [add_dotProduct,ih,jh,add_zero]
  | smul a x _ ih => rw [smul_dotProduct,ih,smul_zero]

lemma small (hs : S.card ≤ k) : Improve G k S := by
  intro x hx p hg hf U hU hp
  let T := S.erase x
  have ht : T.card < k := (card_erase_lt_of_mem hx).trans_le hs
  have li : LinearIndepOn ℝ p (T : Set (Fin n)) := hf T (by rfl) ht.le
  by_cases a : p x ∈ span ℝ (p '' (T : Set (Fin n)))
  · obtain ⟨u,hu,nu⟩ := normal p T ht
    let f : ℝ → Rep n k := fun t => Function.update p x (p x + t • u)
    have cf : Continuous f := by
      apply continuous_pi
      intro i
      by_cases h : i = x
      · subst i
        simp only [f,Function.update_self]
        fun_prop
      simp only [f,Function.update_of_ne h]
      exact continuous_const
    have zero : f 0 = p := by simp [f]
    have ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), f t ∈ U :=
      (cf.continuousAt.continuousWithinAt) (hU.mem_nhds (zero.symm ▸ hp))
    obtain ⟨t,hu',ne⟩ := (ev.and self_mem_nhdsWithin).exists
    have nz : t ≠ 0 := ne
    refine ⟨f t,hu',patch (hg.mono (erase_subset _ _)) _ ?_,free_full ?_⟩
    · intro i hi na
      obtain ⟨e,b⟩ := mem_erase.mp hi
      rw [dotProduct_add,dotProduct_smul,hu i hi,hg _ b _ hx e (fun l => na l.symm),
        smul_zero,add_zero]
    have eq : Set.EqOn p (f t) (T : Set (Fin n)) := fun i hi =>
      (Function.update_of_ne (mem_erase.mp hi).1 _ _).symm
    have lj : LinearIndepOn ℝ (f t) (T : Set (Fin n)) := li.congr eq
    have ex : f t x ∉ span ℝ (f t '' (T : Set (Fin n))) := by
      rw [← eq.image_eq]
      simp only [f,Function.update_self]
      intro h
      have he := (span ℝ (p '' (T : Set (Fin n)))).sub_mem h a
      rw [add_sub_cancel_left] at he
      exact nu ((Submodule.smul_mem_iff _ nz).mp he)
    have fin := lj.insert ex
    rw [show insert x (T : Set (Fin n)) = S by rw [← coe_insert]; simp [T,hx]] at fin
    exact fin
  have fin := li.insert a
  rw [show insert x (T : Set (Fin n)) = S by rw [← coe_insert]; simp [T,hx]] at fin
  exact ⟨p,hp,hg,free_full fin⟩

end OrthoRep

namespace OrthoRep
open Finset
variable {k n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}

lemma large (conn : Linked G k) (ih : ∀ x ∈ S, Improve G k (S.erase x))
    (big : k < S.card) : Improve G k S := by
  classical
  intro x hx p hg hf U ho hp
  have combine : ∀ T : Finset (Fin n), T ⊆ S →
      ∃ q ∈ U, Orth G S q ∧ Full (S.erase x) q ∧ ∀ y ∈ T, Full (S.erase y) q := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨p,hp,hg,hf,by simp⟩
    | @insert y T _ h =>
      intro ht
      obtain ⟨a,b⟩ := insert_subset_iff.mp ht
      obtain ⟨q,hq,gq,fq,wq⟩ := h b
      let V := U ∩ {r : Rep n k | Full (S.erase x) r} ∩
        {r : Rep n k | ∀ i ∈ T, Full (S.erase i) r}
      have op : IsOpen V := by
        refine (ho.inter (full_open _)).inter ?_
        simp only [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => full_open _
      obtain ⟨r,⟨⟨hr,fr⟩,wr⟩,gr,yr⟩ := spread conn ih big op hx ⟨q,⟨⟨hq,fq⟩,wq⟩,gq,fq⟩ y a
      refine ⟨r,hr,gr,fr,?_⟩
      intro j hj
      rcases mem_insert.mp hj with e|e
      · subst j; exact yr
      exact wr j e
  obtain ⟨q,hq,gq,_,fq⟩ := combine S (by rfl)
  refine ⟨q,hq,gq,?_⟩
  intro T ht hc
  obtain ⟨y,hy,ny⟩ := not_subset.mp (show ¬ S ⊆ T from
    fun e => big.not_ge ((card_le_card e).trans hc))
  exact fq y hy T (fun i hi => mem_erase.mpr ⟨fun e => ny (e ▸ hi),ht hi⟩) hc

theorem improve (conn : Linked G k) (S : Finset (Fin n)) : Improve G k S := by
  by_cases h : S.card ≤ k
  · exact small h
  exact large conn (fun x hx => improve conn (S.erase x)) (lt_of_not_ge h)
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hx

theorem construct (conn : Linked G k) (S : Finset (Fin n)) :
    ∃ p : Rep n k, Orth G S p ∧ Full S p := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,by simp [Orth],free_full ?_⟩
    exact linearIndependent_empty_type
  | @insert x S hx ih =>
    obtain ⟨p,hg,hf⟩ := ih
    let q := Function.update p x 0
    have gq : Orth G (insert x S) q :=
      patch (by rw [erase_insert hx]; exact hg) _ (by intros; exact dotProduct_zero _)
    have fq : Full ((insert x S).erase x) q := by
      rw [erase_insert hx]
      exact hf.congr fun i hi => (Function.update_of_ne (show i ≠ x from
        fun e => hx (e ▸ hi)) _ _).symm
    obtain ⟨r,_,hr,fr⟩ := improve conn _ x (mem_insert_self _ _) q gq fq
      Set.univ isOpen_univ (Set.mem_univ _)
    exact ⟨r,hr,fr⟩
end OrthoRep


namespace OrthoRep
open Finset Matrix Module
variable {n k d : ℕ} {p : Rep n k}

noncomputable def dep (p : Rep n k) : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  (Matrix.of p).vecMulLinear

abbrev Null (p : Rep n k) := LinearMap.ker (dep p)

lemma null_sum {c : Fin n → ℝ} : c ∈ Null p ↔ ∑ i, c i • p i = 0 := by
  change c ᵥ* Matrix.of p = 0 ↔ _
  rw [vecMul_eq_sum]
  rfl

def restrictD (p : Rep n k) (T : Finset (Fin n)) : Null p →ₗ[ℝ] (T → ℝ) where
  toFun c i := c.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrict_inj (hf : Full univ p) (T : Finset (Fin n)) (ht : T.card + k = n) :
    Function.Injective (restrictD p T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  have z : ∀ i ∈ T, c.val i = 0 := fun i hi => congrFun hc (⟨i,hi⟩ : T)
  have H := hf Tᶜ (subset_univ _) (by rw [card_compl,Fintype.card_fin]; omega)
  have l : ∑ i : ↥(Tᶜ), c.val i • p i = 0 := by
    rw [Finset.sum_coe_sort (Tᶜ) (fun i => c.val i • p i)]
    rw [sum_subset (subset_univ _) (by
      intro i _ hi
      simp [z i (by simpa using hi)])]
    exact null_sum.mp c.property
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ T
  · exact z i hi
  exact Fintype.linearIndependent_iff.mp H (fun j => c.val j) l ⟨i,mem_compl.mpr hi⟩

lemma restrict_bij (hf : Full univ p) (T : Finset (Fin n)) (ht : T.card + k = n) :
    Function.Bijective (restrictD p T) := by
  have inj := restrict_inj hf T ht
  refine ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp inj⟩
  apply Nat.le_antisymm (LinearMap.finrank_le_finrank_of_injective inj)
  have a := (dep p).finrank_range_add_finrank_ker
  have b := (dep p).range.finrank_le
  simp only [finrank_pi,Fintype.card_fin,Fintype.card_coe] at a b ⊢
  unfold Null
  omega

lemma nonzero_coords (hf : Full univ p) (hk : k < n) :
    ∃ c : Fin n → ℝ, c ∈ Null p ∧ ∀ i, c i ≠ 0 := by
  classical
  have aux : ∀ S : Finset (Fin n), ∃ c : Fin n → ℝ, c ∈ Null p ∧ ∀ i ∈ S, c i ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0,zero_mem _,by simp⟩
    | @insert x S _ ih =>
      obtain ⟨c,hc,nc⟩ := ih
      obtain ⟨T,ht,_,eq⟩ := exists_subsuperset_card_eq
        (subset_univ ({x} : Finset (Fin n))) (n := n-k) (by simp; omega) (by simp)
      obtain ⟨b,hb⟩ := (restrict_bij hf T (by omega)).2 1
      have bx : b.val x = 1 := congrFun hb (⟨x,ht (mem_singleton_self _)⟩ : T)
      obtain ⟨t,nt⟩ := Infinite.exists_notMem_finset
        ((insert x S).image fun i => -c i / b.val i)
      refine ⟨c + t • b.val,add_mem hc ((Null p).smul_mem t b.property),?_⟩
      intro i hi
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      by_cases h : b.val i = 0
      · rcases mem_insert.mp hi with e|e
        · subst i; simp [bx] at h
        simpa [h] using nc i e
      intro e
      exact nt (mem_image.mpr ⟨i,hi,((eq_div_iff h).mpr (by linarith)).symm⟩)
  simpa using aux univ

end OrthoRep

namespace Allocation
open Finset
abbrev Vec (n d : ℕ) := Fin n × Fin d → ℝ
variable {n d : ℕ} (p : Fin n → Fin d → ℝ)

def half (i j : Fin n) : Vec n d :=
  fun z => if z.1 = i then p i z.2 - p j z.2 else 0

def bar (i j : Fin n) : Vec n d := half p i j + half p j i

theorem bar_comm (i j : Fin n) : bar p i j = bar p j i := add_comm _ _

@[simp] theorem bar_diag (i : Fin n) : bar p i i = 0 := by
  ext z
  simp [bar,half]

theorem bar_eq_row (G : SimpleGraph (Fin n))
    (e : {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}) :
    bar p e.val.1 e.val.2 = rigidityMatrix G p e := by
  ext z
  have h := e.property.1.ne
  simp only [bar,half,Pi.add_apply,rigidityMatrix]
  split_ifs with h1 h2 <;> grind

lemma pair_in (W : Finset (Fin n)) (x y : Fin n) (hx : x ∈ W) (hy : y ∈ W)
    (hne : x ≠ y) (L : Submodule ℝ (Vec n d))
    (f : Fin n → Fin n → Vec n d) (hs : f y x = f x y)
    (hz : ∑ e ∈ W ×ˢ W, f e.1 e.2 = 0)
    (ho : ∀ i ∈ W, ∀ j ∈ W, ¬(i = x ∧ j = y) → ¬(i = y ∧ j = x) → f i j ∈ L) :
    f x y ∈ L := by
  let A := W ×ˢ W
  have ha : (x,y) ∈ A := mem_product.mpr ⟨hx,hy⟩
  have hb : (y,x) ∈ A.erase (x,y) :=
    mem_erase.mpr ⟨by simp [hne.symm], mem_product.mpr ⟨hy,hx⟩⟩
  let g := fun e : Fin n × Fin n => f e.1 e.2
  have hrest : ∑ e ∈ (A.erase (x,y)).erase (y,x), g e ∈ L := by
    apply L.sum_mem
    rintro ⟨i,j⟩ h
    simp only [A,mem_erase,mem_product,ne_eq,Prod.mk.injEq] at h
    exact ho i h.2.2.1 j h.2.2.2 h.2.1 h.1
  change ∑ e ∈ A, g e = 0 at hz
  rw [← add_sum_erase A g ha,← add_sum_erase _ g hb,← add_assoc] at hz
  have he : f x y + f y x ∈ L := by
    rw [show f x y + f y x = _ from eq_neg_of_add_eq_zero_left hz]
    exact L.neg_mem hrest
  rw [hs,← two_smul ℝ] at he
  exact (L.smul_mem_iff (by norm_num : (2:ℝ) ≠ 0)).mp he

end Allocation

namespace Allocation
open Finset
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}

def supported (p : Fin n → Fin d → ℝ) (G : SimpleGraph (Fin n))
    (L : Submodule ℝ (Vec n d)) : Prop := ∀ i j, G.Adj i j → bar p i j ∈ L

noncomputable def rows (p : Fin n → Fin d → ℝ) (G : SimpleGraph (Fin n)) :=
  Submodule.span ℝ (Set.range (rigidityMatrix G p))

theorem rows_support (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    supported p G (rows p G) := by
  have h (i j : Fin n) (lt : i < j) (a : G.Adj i j) : bar p i j ∈ rows p G :=
    Submodule.subset_span ⟨⟨(i,j),lt,a⟩,(bar_eq_row p G ⟨(i,j),lt,a⟩).symm⟩
  intro i j a
  rcases a.ne.lt_or_gt with lt | gt
  · exact h i j lt a
  · rw [bar_comm]
    exact h j i gt a.symm

theorem rank_rows (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    (rigidityMatrix G p).rank = Module.finrank ℝ (rows p G) :=
  Matrix.rank_eq_finrank_span_row _

open SimpleGraph
abbrev Edge (G : SimpleGraph (Fin n)) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}

def orient (G : SimpleGraph (Fin n)) (e : Edge G) : G.edgeSet :=
  ⟨s(e.val.1,e.val.2),e.property.2⟩

lemma orient_bij (G : SimpleGraph (Fin n)) : Function.Bijective (orient G) := by
  constructor
  · rintro ⟨⟨a,b⟩,hab,h⟩ ⟨⟨u,v⟩,huv,_⟩ he
    change a < b at hab
    change u < v at huv
    have he' : s(a,b) = s(u,v) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp he' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact False.elim (lt_asymm hab huv)
  · rintro ⟨e,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      change G.Adj a b at he
      rcases he.ne.lt_or_gt with h|h
      · exact ⟨⟨(a,b),h,he⟩,rfl⟩
      exact ⟨⟨(b,a),h,he.symm⟩,Subtype.ext Sym2.eq_swap⟩

lemma rank_le_edges (G : SimpleGraph (Fin n)) (p : Fin n → Fin d → ℝ) :
    (rigidityMatrix G p).rank ≤ G.edgeSet.ncard := by
  classical
  let := Fintype.ofFinite (Edge G)
  let := Fintype.ofFinite G.edgeSet
  rw [← Set.fintypeCard_eq_ncard, ← Fintype.card_congr (Equiv.ofBijective _ (orient_bij G))]
  exact Matrix.rank_le_card_height _

theorem no_redundancy {G : SimpleGraph (Fin n)} (hr : rankRigid G p)
    (hc : G.edgeSet.ncard = d*n - (d+1).choose 2) {x y : Fin n} (h : G.Adj x y)
    : bar p x y ∉ rows p (G.deleteEdges {s(x,y)}) := by
  intro hxy
  let H := G.deleteEdges {s(x,y)}
  have hs : supported p G (rows p H) := by
    intro i j hij
    by_cases h' : s(i,j) = s(x,y)
    · rcases Sym2.eq_iff.mp h' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hxy
      · rw [bar_comm]; exact hxy
    exact rows_support H p i j (deleteEdges_adj.mpr ⟨hij,h'⟩)
  have hle : rows p G ≤ rows p H := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    rw [← bar_eq_row]
    exact hs _ _ e.property.2
  have hrank := Submodule.finrank_mono hle
  rw [← rank_rows,← rank_rows,show (rigidityMatrix G p).rank = _ from hr,← hc] at hrank
  have hlt : H.edgeSet.ncard < G.edgeSet.ncard := by
    unfold H
    rw [edgeSet_deleteEdges]
    exact Set.ncard_sdiff_singleton_lt_of_mem (show s(x,y) ∈ G.edgeSet from h)
  exact hlt.not_ge (hrank.trans (rank_le_edges H p))
end Allocation

namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ} {p : Fin n → Fin d → ℝ} {G : SimpleGraph (Fin n)}

lemma equilibrium (w : Fin n → Fin n → ℝ) (sym : ∀ i j, w i j = w j i)
    (h0 : ∀ i, ∑ j, w i j = 0)
    (h1 : ∀ i l, ∑ j, w i j * p j l = 0) :
    ∑ e ∈ univ ×ˢ univ, w e.1 e.2 • bar p e.1 e.2 = 0 := by
  have lone (i : Fin n) : ∑ j, w i j • half p i j = 0 := by
    funext z
    by_cases h : z.1 = i
    · simp only [Finset.sum_apply, Pi.smul_apply, half, h, ↓reduceIte, smul_eq_mul, Pi.zero_apply]
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, h0, h1, zero_mul, sub_zero]
    · simp [Finset.sum_apply,half,h]
  rw [sum_product]
  simp only [bar,smul_add,sum_add_distrib,lone,zero_add]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  exact (sum_congr rfl (fun j _ => congrArg (fun a : ℝ => a • half p i j) (sym j i))).trans
    (lone i)

theorem stress_impossible (hr : rankRigid G p) (hc : G.edgeSet.ncard = d*n - (d+1).choose 2)
    (w : Fin n → Fin n → ℝ) (sym : ∀ i j, w i j = w j i)
    (h0 : ∀ i, ∑ j, w i j = 0)
    (h1 : ∀ i l, ∑ j, w i j * p j l = 0)
    (support : ∀ i j, i ≠ j → ¬G.Adj i j → w i j = 0)
    (x : Fin n) (diag : w x x ≠ 0) : False := by
  have ex : ∃ y, x ≠ y ∧ w x y ≠ 0 := by
    by_contra! h
    have he := h0 x
    rw [sum_eq_single x (fun j _ ne => h j ne.symm) (by simp)] at he
    exact diag he
  obtain ⟨y,ne,nz⟩ := ex
  have a : G.Adj x y := Classical.byContradiction fun h => nz (support x y ne h)
  apply no_redundancy hr hc a
  let H := G.deleteEdges {s(x,y)}
  apply ((rows p H).smul_mem_iff nz).mp
  apply pair_in univ x y (mem_univ _) (mem_univ _) ne (rows p H)
    (fun i j => w i j • bar p i j) _ (equilibrium w sym h0 h1)
  · intro i _ j _ h g
    by_cases eq : i = j
    · subst i; simp
    by_cases adj : G.Adj i j
    · exact (rows p H).smul_mem _ (rows_support H p i j
        (deleteEdges_adj.mpr ⟨adj,fun e => (not_or.mpr ⟨h,g⟩) (Sym2.eq_iff.mp e)⟩))
    simp [support i j eq adj]
  · rw [sym y x,bar_comm]
end Allocation



namespace OrthoRep
open Finset
variable {n k d : ℕ} {p : Rep n k}

lemma interpolate (hf : Full univ p) (hn : d + 1 + k = n)
    {S : Finset (Fin n)} (hs : S.card ≤ d + 1) (v : Fin n → ℝ) :
    ∃ b : Fin n → ℝ, b ∈ Null p ∧ ∀ i ∈ S, b i = v i := by
  obtain ⟨T,sub,_,ht⟩ := exists_subsuperset_card_eq (subset_univ S) hs (by simp; omega)
  obtain ⟨b,hb⟩ := (restrict_bij hf T (by omega)).2 (fun i => v i)
  exact ⟨b.val,b.property,fun i hi => congrFun hb (⟨i,sub hi⟩ : T)⟩

lemma columns (hf : Full univ p) (hn : d + 1 + k = n) {c : Fin n → ℝ}
    (hc : c ∈ Null p) (cn : ∀ i, c i ≠ 0) :
    ∃ u : Fin d → Fin n → ℝ, (∀ j, u j ∈ Null p) ∧
      ∀ b ∈ Null p, ∃ a : ℝ, ∃ t : Fin d → ℝ, b = a • c + ∑ j, t j • u j := by
  classical
  obtain ⟨T,_,ht⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (n := d + 1) (by simp; omega)
  let e := T.equivFinOfCardEq ht
  let z : T := e.symm 0
  let w : Fin d → T := fun j => e.symm j.succ
  choose u hu he using fun j : Fin d => interpolate hf hn ht.le
    (fun i => if i = (w j).val then (1 : ℝ) else 0)
  refine ⟨u,hu,?_⟩
  intro b hb
  let a := b z / c z
  let t : Fin d → ℝ := fun j => b (w j) - a * c (w j)
  let r := a • c + ∑ j, t j • u j
  have hr : r ∈ Null p := add_mem ((Null p).smul_mem a hc)
    (Submodule.sum_mem _ fun j _ => (Null p).smul_mem _ (hu j))
  refine ⟨a,t,?_⟩
  suffices eq : (⟨b,hb⟩ : Null p) = ⟨r,hr⟩ from congrArg Subtype.val eq
  apply restrict_inj hf T (by omega)
  funext i
  change b i = a * c i + (∑ j, t j • u j) i
  rw [Finset.sum_apply]
  obtain ⟨l,rfl⟩ := e.symm.surjective i
  cases l using Fin.cases with
  | zero =>
    change b z = a * c z + ∑ j, (t j • u j) z
    have nz : ∀ j, z.val ≠ (w j).val := by
      intro j eq
      exact (Fin.succ_ne_zero j) (e.symm.injective (Subtype.ext eq)).symm
    simp [Pi.smul_apply,he _ _ z.property,nz,a,div_mul_cancel₀ _ (cn _)]
  | succ l =>
    change b (w l) = a * c (w l) + ∑ j, (t j • u j) (w l)
    have ew : ∀ j, (w l).val = (w j).val ↔ l = j :=
      fun j => ⟨fun eq => Fin.succ_injective _ (e.symm.injective (Subtype.ext eq)),
        fun eq => eq ▸ rfl⟩
    simp [Pi.smul_apply,he _ _ (w l).property,ew,t]

end OrthoRep

namespace OrthoRep
open Finset
variable {n k d : ℕ} {p : Rep n k}

lemma position (hf : Full univ p) (hn : d + 1 + k = n) {c : Fin n → ℝ}
    (hc : c ∈ Null p) (cn : ∀ i, c i ≠ 0) :
    ∃ q : Rep n d, inGeneralPosition q ∧ ∀ j, (fun i => c i * q i j) ∈ Null p := by
  classical
  obtain ⟨u,hu,span⟩ := columns hf hn hc cn
  let q : Rep n d := fun i j => u j i / c i
  refine ⟨q,?_,fun j => ?_⟩
  · intro S hs
    apply (affineIndependent_iff_of_fintype ℝ _).mpr
    intro w hw he x
    simp only [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ w (fun i : S => q i.val) hw (0 : Fin d → ℝ),
      vsub_eq_sub,Finset.weightedVSubOfPoint_apply,sub_zero] at he
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      ∑ i : S, (w i / c i) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i.val
    have val (b : Fin n → ℝ) : L b = ∑ i : S, (w i / c i) * b i := by
      simp [L,LinearMap.sum_apply]
    have lc : L c = 0 := by
      rw [val]
      simpa only [div_mul_cancel₀ _ (cn _)] using hw
    have lu (j : Fin d) : L (u j) = 0 := by
      rw [val]
      have e := congrFun he j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,q] at e
      rw [← e]
      exact sum_congr rfl fun i _ => by ring
    obtain ⟨b,hb,eb⟩ := interpolate hf hn hs (fun i => if i = x.val then c i else 0)
    obtain ⟨a,t,eq⟩ := span b hb
    have zb : L b = 0 := by
      rw [eq,map_add,map_smul,map_sum]
      simp [lc,lu]
    rw [val,sum_eq_single x] at zb
    · simpa [eb _ x.property,cn] using zb
    · intro i _ ne
      rw [eb _ i.property,ite_eq_right (fun e => ne (Subtype.ext e)),mul_zero]
    simp
  · have eq : (fun i => c i * q i j) = u j := by
      funext i
      exact mul_div_cancel₀ _ (cn i)
    rw [eq]
    exact hu j
end OrthoRep

namespace OrthoRep
open Finset Matrix
variable {n k d : ℕ} {p : Rep n k} {G : SimpleGraph (Fin n)}

lemma linked (h : highConnectivity G d) (hn : d + 1 + k = n) : Linked G k := by
  intro S big A sub ha ne
  have hc : Sᶜ.card ≤ d := by rw [card_compl,Fintype.card_fin]; omega
  have hb : (S \ A).Nonempty := by
    obtain ⟨i,hi,ni⟩ := not_subset.mp (show ¬ S ⊆ A from fun e => ne (Subset.antisymm sub e))
    exact ⟨i,mem_sdiff.mpr ⟨hi,ni⟩⟩
  obtain ⟨i,hi,j,hj,e⟩ := h Sᶜ A (S \ A) hc ha hb disjoint_sdiff_self_right
    (by rw [union_sdiff_of_subset sub]; ext; simp)
  exact ⟨i,hi,j,(mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2,e⟩

lemma balance (p : Rep n k) (c : Fin n → ℝ) (hc : c ∈ Null p)
    (i : Fin n) : ∑ j, c j * (p i ⬝ᵥ p j) = 0 := by
  have h := congrArg (fun v => p i ⬝ᵥ v) (null_sum.mp hc)
  simpa only [dotProduct_sum,dotProduct_smul,smul_eq_mul,dotProduct_zero] using h

theorem separate (hn : d + 1 + k = n) (hk : 0 < k)
    (hc : G.edgeSet.ncard = d*n - (d+1).choose 2)
    (rig : ∀ q : Rep n d, inGeneralPosition q → rankRigid G q) :
    ¬ highConnectivity G d := by
  intro con
  obtain ⟨r,ho,hf⟩ := construct (linked con hn) univ
  obtain ⟨c,cm,cn⟩ := nonzero_coords hf (by omega)
  obtain ⟨q,gq,col⟩ := position hf hn cm cn
  let w := fun i j => c i * (c j * (r i ⬝ᵥ r j))
  let x : Fin n := ⟨0,by omega⟩
  apply Allocation.stress_impossible (rig q gq) hc w _ _ _ _ x
  · have li := hf {x} (subset_univ _) (by rw [card_singleton]; omega)
    have ne : r x ≠ 0 := LinearIndependent.ne_zero (⟨x,mem_singleton_self _⟩ : ↥({x} : Finset (Fin n))) li
    exact mul_ne_zero (cn _) (mul_ne_zero (cn _) (mt dotProduct_self_eq_zero.mp ne))
  · intro i j
    unfold w
    rw [dotProduct_comm (r i)]
    ring
  · intro i
    simp only [w,← mul_sum,balance r c cm,mul_zero]
  · intro i l
    have h := balance r _ (col l) i
    calc
      _ = c i * ∑ j, c j * q j l * (r i ⬝ᵥ r j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        unfold w
        ring
      _ = 0 := by rw [h,mul_zero]
  · intro i j ne a
    simp only [w,ho _ (mem_univ i) _ (mem_univ j) ne a,mul_zero]

end OrthoRep

end

def fills {V : Type} (r : ℕ) (G H : SimpleGraph V) : Prop :=
  ∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧
    (∀ u v, H.Adj u v ↔ G.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧
    ∃ S : Finset V, S.card = r ∧ x ∈ S ∧ y ∈ S ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v


namespace Allocation
open Finset
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}
lemma independent_on (hp : inGeneralPosition p) (x : Fin n) (T : Finset (Fin n))
    (hc : T.card = d) (hx : x ∉ T) :
    LinearIndepOn ℝ (fun i => p i - p x) ↑T := by
  let S := insert x T
  let a : S := ⟨x,mem_insert_self _ _⟩
  have h := hp S (by simp [S,hx,hc])
  have li := (affineIndependent_iff_linearIndependent_vsub ℝ _ a).mp h
  let e : T → {i : S // i ≠ a} := fun t =>
    ⟨⟨t.val,mem_insert_of_mem t.property⟩,fun eq =>
      hx ((show t.val = x from congrArg Subtype.val eq) ▸ t.property)⟩
  exact li.comp e (fun _ _ eq => Subtype.ext (congrArg (fun i => i.val.val) eq))
theorem stress (hp : inGeneralPosition p) (W : Finset (Fin n)) (hw : W.card = d+2) :
    ∃ c : Fin n → ℝ, (∀ i ∈ W, c i ≠ 0) ∧
      ∑ i ∈ W, c i = 0 ∧ ∑ i ∈ W, c i • p i = 0 := by
  classical
  let a := fun i => (p i, (1:ℝ))
  have hdep : ¬ LinearIndepOn ℝ a ↑W := by
    intro hi
    have h := LinearIndependent.fintype_card_le_finrank hi
    simp [Module.finrank_prod,hw] at h
  obtain ⟨c,hc,j,hj,hne⟩ := not_linearIndepOn_finset_iff.mp hdep
  have h0 : ∑ i ∈ W, c i = 0 := by
    simpa [a,Prod.snd_sum] using congrArg Prod.snd hc
  have h1 : ∑ i ∈ W, c i • p i = 0 := by
    simpa [a,Prod.fst_sum] using congrArg Prod.fst hc
  refine ⟨c,?_,h0,h1⟩
  intro i hi hz
  have hij : j ≠ i := by rintro rfl; contradiction
  let S := W.erase i
  have hjS : j ∈ S := mem_erase.mpr ⟨hij,hj⟩
  have hs : S.card = d+1 := by simp [S,card_erase_of_mem hi,hw]
  have hsum : ∑ k ∈ S, c k = 0 := by
    rw [← add_sum_erase W c hi,hz,zero_add] at h0
    exact h0
  have he : ∑ k ∈ S, c k • (p k - p j) = 0 := by
    rw [← add_sum_erase W (fun k => c k • p k) hi,hz,zero_smul,zero_add] at h1
    change ∑ k ∈ S, c k • p k = 0 at h1
    simp only [smul_sub,sum_sub_distrib,← sum_smul,hsum,h1,zero_smul,sub_zero]
  rw [← add_sum_erase S _ hjS,sub_self,smul_zero,zero_add] at he
  have hk := independent_on hp j (S.erase j)
    (by rw [card_erase_of_mem hjS,hs]; omega) (notMem_erase _ _)
  have hzero := linearIndepOn_finset_iff.mp hk c he
  rw [← add_sum_erase S c hjS,sum_eq_zero hzero,add_zero] at hsum
  exact hne hsum
end Allocation


namespace Allocation
open Finset
variable {n d : ℕ} (p : Fin n → Fin d → ℝ)
lemma stress_cancel (W : Finset (Fin n)) (c : Fin n → ℝ)
    (h0 : ∑ i ∈ W, c i = 0) (h1 : ∑ i ∈ W, c i • p i = 0) :
    ∑ e ∈ W ×ˢ W, (c e.1 * c e.2) • bar p e.1 e.2 = 0 := by
  have lone (i : Fin n) : ∑ j ∈ W, (c i * c j) • half p i j = 0 := by
    funext z
    by_cases h : z.1 = i
    · have h2 := congrFun h1 z.2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
      simp only [Finset.sum_apply, Pi.smul_apply, half, h, ↓reduceIte, smul_eq_mul, Pi.zero_apply,
        mul_assoc]
      rw [← mul_sum]
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, h0, h2, zero_mul, sub_zero, mul_zero]
    · simp [Finset.sum_apply,half,h]
  rw [sum_product]
  simp only [bar,smul_add,sum_add_distrib,lone,zero_add]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => by simpa only [mul_comm] using lone i

end Allocation
namespace Allocation
open Finset
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}
lemma clique_in (hp : inGeneralPosition p) (W : Finset (Fin n)) (hw : W.card = d+2)
    (x y : Fin n) (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y)
    (L : Submodule ℝ (Vec n d))
    (h : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ¬(i = x ∧ j = y) → ¬(i = y ∧ j = x) → bar p i j ∈ L) :
    bar p x y ∈ L := by
  obtain ⟨c,hc,h0,h1⟩ := stress hp W hw
  apply (L.smul_mem_iff (mul_ne_zero (hc x hx) (hc y hy))).mp
  refine pair_in W x y hx hy hne L (fun i j => (c i * c j) • bar p i j)
    ?_ (stress_cancel p W c h0 h1) ?_
  · rw [mul_comm,bar_comm]
  · intro i hi j hj a b
    apply L.smul_mem
    by_cases hij : i = j
    · subst j
      simp
    exact h i hi j hj hij a b

theorem supported.fill {G H : SimpleGraph (Fin n)} {L : Submodule ℝ (Vec n d)}
    (hG : supported p G L) (hp : inGeneralPosition p) (e : fills (d+2) G H) :
    supported p H L := by
  obtain ⟨x,y,hne,_,he,W,hw,hx,hy,hW⟩ := e
  have hxy : bar p x y ∈ L := by
    apply clique_in hp W hw x y hx hy hne
    intro i hi j hj hij h1 h2
    exact hG i j (((he i j).mp (hW i hi j hj hij)).resolve_right (not_or.mpr ⟨h1,h2⟩))
  intro i j hij
  rcases (he i j).mp hij with hij|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hG i j hij
  · exact hxy
  · rw [bar_comm]
    exact hxy

theorem full_support {G : SimpleGraph (Fin n)} (hp : inGeneralPosition p)
    (path : Relation.ReflTransGen (fills (d+2)) G ⊤) :
    supported p ⊤ (rows p G) := by
  generalize (⊤ : SimpleGraph (Fin n)) = H at path ⊢
  induction path with
  | refl => exact rows_support G p
  | tail _ e ih => exact ih.fill hp e

end Allocation

namespace Allocation
open Finset Module
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}

def atVertex (L : Submodule ℝ (Vec n d)) (x : Fin n) : L →ₗ[ℝ] (Fin d → ℝ) where
  toFun v j := -v.val (x,j)
  map_add' := by intros; ext; simp [add_comm]
  map_smul' := by intros; ext; simp

lemma projected_rank (hp : inGeneralPosition p) (hn : d < n)
    (L : Submodule ℝ (Vec n d)) (x : Fin n) (S : Finset (Fin n)) (hx : x ∉ S)
    (h : ∀ i ∈ S, bar p x i ∈ L) :
    min d S.card ≤ finrank ℝ (LinearMap.range (atVertex L x)) := by
  classical
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (min_le_right d S.card)
  have hs : T ⊆ univ.erase x := by
    intro i hi
    exact mem_erase.mpr ⟨by rintro rfl; exact hx (hT hi),mem_univ _⟩
  obtain ⟨U,htu,hu,huc⟩ := exists_subsuperset_card_eq hs
    (hc.le.trans (min_le_left _ _)) (by simp; omega : d ≤ (univ.erase x).card)
  have hind := independent_on hp x U huc (fun e => notMem_erase x _ (hu e))
  have hli : LinearIndependent ℝ (fun i : T => p i - p x) :=
    hind.mono (show (T : Set (Fin n)) ⊆ U from fun _ hi => htu hi)
  have hle : Submodule.span ℝ (Set.range (fun i : T => p i - p x)) ≤
      LinearMap.range (atVertex L x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he : x ≠ i.val := (mem_erase.mp (hs i.property)).1.symm
    refine ⟨⟨_, h i (hT i.property)⟩,?_⟩
    ext j
    simp [atVertex, bar, half, he]
  have b := Submodule.finrank_mono hle
  rwa [finrank_span_eq_card hli,Fintype.card_coe,hc] at b

theorem rank_lower_aux (hp : inGeneralPosition p) (hn : d < n)
    (S : Finset (Fin n)) (L : Submodule ℝ (Vec n d))
    (h : ∀ i ∈ S, ∀ j ∈ S, bar p i j ∈ L) :
    d * S.card + (d+1-S.card).choose 2 ≤ finrank ℝ L + (d+1).choose 2 := by
  classical
  induction S using Finset.induction_on generalizing L with
  | empty => simp
  | @insert x S hx ih =>
    let f := atVertex L x
    have hr := projected_rank hp hn L x S hx
      (fun i hi => h x (mem_insert_self _ _) i (mem_insert_of_mem hi))
    let K := (LinearMap.ker f).map L.subtype
    have hk : ∀ i ∈ S, ∀ j ∈ S, bar p i j ∈ K := by
      intro i hi j hj
      have hxi : x ≠ i := by rintro rfl; contradiction
      have hxj : x ≠ j := by rintro rfl; contradiction
      refine ⟨⟨_, h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)⟩,?_,rfl⟩
      apply LinearMap.mem_ker.mpr
      ext k
      simp [f,atVertex,bar,half,hxi,hxj]
    have hb := ih K hk
    unfold K at hb
    rw [Submodule.finrank_map_subtype_eq] at hb
    have ht := f.finrank_range_add_finrank_ker
    change min d S.card ≤ finrank ℝ (LinearMap.range f) at hr
    rw [card_insert_of_notMem hx,Nat.mul_succ]
    have he : (d+1-S.card).choose 2 = (d+1-(S.card+1)).choose 2 + (d-S.card) := by
      by_cases hsd : S.card ≤ d
      · rw [show d+1-S.card = (d-S.card)+1 by omega,
            show d+1-(S.card+1) = d-S.card by omega,Nat.choose_succ_succ,Nat.choose_one_right]
        exact Nat.add_comm _ _
      · rw [show d+1-S.card = 0 by omega,show d+1-(S.card+1) = 0 by omega,
            show d-S.card = 0 by omega]; simp
    omega
end Allocation

namespace Allocation
variable {n d : ℕ} {p : Fin n → Fin d → ℝ}
open SimpleGraph
lemma rank_lower {G : SimpleGraph (Fin n)} (hp : inGeneralPosition p)
    (hn : d < n) (path : Relation.ReflTransGen (fills (d+2)) G ⊤) :
    d*n - (d+1).choose 2 ≤ (rigidityMatrix G p).rank := by
  have h := rank_lower_aux hp hn Finset.univ (rows p G) (by
    intro i _ j _
    by_cases h : i = j
    · subst j; simp
    exact full_support hp path i j h)
  rw [Finset.card_univ,Fintype.card_fin,← rank_rows] at h
  omega

end Allocation
namespace Allocation
open Finset SimpleGraph
variable {n d : ℕ}

structure ClosedOn (d : ℕ) (U : Finset (Fin n)) (R : Fin n → Fin n → Prop) : Prop where
  diag : ∀ i, R i i
  symm : ∀ {i j}, R i j → R j i
  step : ∀ (W : Finset (Fin n)), W ⊆ U → W.card = d+2 →
    ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
      (∀ i ∈ W, ∀ j ∈ W, i ≠ j → ¬(i = x ∧ j = y) → ¬(i = y ∧ j = x) → R i j) → R x y

theorem path_le {G H : SimpleGraph (Fin n)}
    (e : Relation.ReflTransGen (fills (d+2)) G H) : G ≤ H := by
  induction e with
  | refl => exact le_rfl
  | tail _ e ih =>
    obtain ⟨_,_,_,_,adj,_⟩ := e
    exact le_trans ih (fun i j h => (adj i j).mpr (.inl h))

lemma maximal_path (G : SimpleGraph (Fin n)) (d : ℕ) :
    ∃ H, Relation.ReflTransGen (fills (d+2)) G H ∧
      ClosedOn d univ (fun i j => i = j ∨ H.Adj i j) := by
  classical
  let A := univ.filter (Relation.ReflTransGen (fills (d+2)) G)
  have ha : G ∈ A := mem_filter.mpr ⟨mem_univ _,.refl⟩
  obtain ⟨H,hH,hmax⟩ := exists_max_image A (fun H => H.edgeSet.ncard) ⟨_,ha⟩
  have hpath := (mem_filter.mp hH).2
  refine ⟨H,hpath,fun _ => .inl rfl,fun e => e.imp Eq.symm Adj.symm,?_⟩
  intro W _ hw x hx y hy hxy h
  by_contra hd
  have hn : ¬ H.Adj x y := fun a => hd (.inr a)
  let K := H ⊔ SimpleGraph.fromRel (fun i j => i = x ∧ j = y)
  have e (i j) : K.Adj i j ↔ H.Adj i j ∨ (i=x ∧ j=y) ∨ (i=y ∧ j=x) := by
    simp only [K,sup_adj,SimpleGraph.fromRel_adj]
    grind
  have he : fills (d+2) H K := by
    refine ⟨x,y,hxy,hn,e,W,hw,hx,hy,?_⟩
    intro i hi j hj hij
    rw [e]
    by_cases h1 : i=x ∧ j=y
    · exact .inr (.inl h1)
    by_cases h2 : i=y ∧ j=x
    · exact .inr (.inr h2)
    exact .inl ((h i hi j hj hij h1 h2).resolve_left hij)
  have hlt : H < K := by
    refine lt_of_le_not_ge le_sup_left (fun hle => hn (hle ?_))
    exact (e x y).mpr (.inr (.inl ⟨rfl,rfl⟩))
  exact (Set.ncard_lt_ncard (edgeSet_strict_mono hlt)).not_ge
    (hmax K (mem_filter.mpr ⟨mem_univ _,hpath.tail he⟩))

abbrev loc (U : Finset (Fin n)) := U.orderEmbOfFin rfl

lemma loc_mem (U : Finset (Fin n)) (i : Fin U.card) : loc U i ∈ U :=
  orderEmbOfFin_mem U rfl i

lemma exists_loc {U : Finset (Fin n)} {x : Fin n} (hx : x ∈ U) : ∃ i, loc U i = x := by
  change x ∈ Set.range (U.orderEmbOfFin rfl)
  rwa [range_orderEmbOfFin]

lemma pull_closed {U : Finset (Fin n)} {R : Fin U.card → Fin U.card → Prop}
    (hr : ClosedOn d univ R) (f : Fin n → Fin U.card) (hf : Function.LeftInverse f (loc U)) :
    ClosedOn d U (fun i j => R (f i) (f j)) := by
  have hi : Set.InjOn f ↑U := by
    intro i h j k he
    obtain ⟨a,rfl⟩ := exists_loc (U := U) h
    obtain ⟨b,rfl⟩ := exists_loc (U := U) k
    rw [hf a,hf b] at he
    rw [he]
  refine ⟨fun _ => hr.diag _,fun h => hr.symm h,?_⟩
  intro W hw hc x hx y hy hxy h
  apply hr.step (W.image f) (subset_univ _) (by
    rw [card_image_of_injOn (hi.mono (show (W : Set (Fin n)) ⊆ (U : Set (Fin n)) from fun _ h => hw h)),hc])
    _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy) (fun e => hxy (hi (hw hx) (hw hy) e))
  intro i h1 j h2 hij a b
  obtain ⟨i,hi, rfl⟩ := mem_image.mp h1
  obtain ⟨j,hj, rfl⟩ := mem_image.mp h2
  exact h i hi j hj (fun e => hij (congrArg f e))
    (fun e => a (e.imp (congrArg f) (congrArg f)))
    (fun e => b (e.imp (congrArg f) (congrArg f)))

end Allocation

namespace Allocation
open Finset
variable {n d : ℕ} {S U V : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    {R : Fin n → Fin n → Prop}
lemma attach (hr : ClosedOn d U R) {B : Finset (Fin n)} (hb : B ⊆ U)
    (hc : B.card = d) (hcl : ∀ i ∈ B, ∀ j ∈ B, R i j)
    {x y : Fin n} (hx : x ∈ U) (hy : y ∈ U)
    (h1 : ∀ i ∈ B, R x i) (h2 : ∀ i ∈ B, R y i) : R x y := by
  classical
  by_cases h : x = y
  · subst y; exact hr.diag _
  by_cases hxb : x ∈ B
  · exact hr.symm (h2 x hxb)
  by_cases hyb : y ∈ B
  · exact h1 y hyb
  apply hr.step (insert x (insert y B)) (insert_subset hx (insert_subset hy hb))
    (by simp [h,hxb,hyb,hc]) x (mem_insert_self _ _) y (by simp) h
  intro i hi j hj _ a b
  have h3 (k) (hk : k ∈ B) := hr.symm (h1 k hk)
  have h4 (k) (hk : k ∈ B) := hr.symm (h2 k hk)
  simp only [mem_insert] at hi hj
  grind

lemma closed_path {H : SimpleGraph (Fin n)} (hr : ClosedOn d univ R)
    (h : ∀ i j, G.Adj i j → R i j) (p : Relation.ReflTransGen (fills (d+2)) G H) :
    ∀ i j, H.Adj i j → R i j := by
  induction p with
  | refl => exact h
  | tail _ e ih =>
    obtain ⟨x,y,ne,_,adj,W,hw,hx,hy,cl⟩ := e
    have he := hr.step W (subset_univ _) hw x hx y hy ne (by
      intro i hi j hj hij a b
      exact ih i j (((adj i j).mp (cl i hi j hj hij)).resolve_right (not_or.mpr ⟨a,b⟩)))
    intro i j hij
    rcases (adj i j).mp hij with a|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ih i j a
    · exact he
    · exact hr.symm he

end Allocation

namespace Mantle
open Allocation Finset SimpleGraph
variable {n d : ℕ} (G : SimpleGraph (Fin n))

def nbr (S : Finset (Fin n)) (x : Fin n) := G.neighborSet x ∩ (S : Set (Fin n))
def edges (S : Finset (Fin n)) := Sym2.map (loc S) '' (G.comap (loc S)).edgeSet

lemma mem_edges {S : Finset (Fin n)} {x y : Fin n} :
    s(x,y) ∈ edges G S ↔ x ∈ S ∧ y ∈ S ∧ G.Adj x y := by
  constructor
  · rintro ⟨e,h,he⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      change G.Adj (loc S a) (loc S b) at h
      rw [Sym2.map_mk,Sym2.eq_iff] at he
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨loc_mem _ _,loc_mem _ _,h⟩
      exact ⟨loc_mem _ _,loc_mem _ _,h.symm⟩
  · rintro ⟨hx,hy,h⟩
    obtain ⟨a,rfl⟩ := exists_loc hx
    obtain ⟨b,rfl⟩ := exists_loc hy
    exact ⟨s(a,b),h,rfl⟩

lemma card_edges (S : Finset (Fin n)) :
    (edges G S).ncard = (G.comap (loc S)).edgeSet.ncard :=
  Set.ncard_image_of_injective _ (Sym2.map.injective (loc S).injective)

lemma univ_edges : edges G univ = G.edgeSet := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => simp [mem_edges]

lemma count_insert {S : Finset (Fin n)} {x : Fin n} (hx : x ∉ S) :
    (edges G (insert x S)).ncard = (edges G S).ncard + (nbr G S x).ncard := by
  classical
  let f : Fin n → Sym2 (Fin n) := fun y => s(x,y)
  have hf : Function.Injective f := by
    intro i j h
    rcases Sym2.eq_iff.mp h with a|a
    · exact a.2
    exact a.2.trans a.1
  have hd : Disjoint (edges G S) (f '' nbr G S x) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨i,_,rfl⟩
    exact hx ((mem_edges G).mp h).1
  have he : edges G (insert x S) = edges G S ∪ f '' nbr G S x := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      rw [mem_edges,Set.mem_union,mem_edges]
      constructor
      · rintro ⟨hi,hj,h⟩
        rcases mem_insert.mp hi with rfl|hiS
        · exact .inr ⟨j,⟨h,(mem_insert.mp hj).resolve_left h.ne.symm⟩,rfl⟩
        rcases mem_insert.mp hj with rfl|hj
        · exact .inr ⟨i,⟨h.symm,hiS⟩,Sym2.eq_swap⟩
        exact .inl ⟨hiS,hj,h⟩
      rintro (⟨hi,hj,h⟩|⟨z,⟨hz,h⟩,e⟩)
      · exact ⟨mem_insert_of_mem hi,mem_insert_of_mem hj,h⟩
      change G.Adj x z at hz
      rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨mem_insert_self _ _,mem_insert_of_mem h,hz⟩
      exact ⟨mem_insert_of_mem h,mem_insert_self _ _,hz.symm⟩
  rw [he,Set.ncard_union_eq hd,Set.ncard_image_of_injective _ hf]

def Tight (d : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  (edges G S).ncard = d*S.card - (d+1).choose 2

lemma clique_size (d : ℕ) : (d+1).choose 2 + (d+1).choose 2 = d*(d+1) := by
  have hc := Nat.choose_two_right (d+1)
  rw [Nat.add_sub_cancel,mul_comm] at hc
  have ev : 2 ∣ d*(d+1) := by
    obtain ⟨k,h⟩ : ∃ k, d=2*k ∨ d+1=2*k := ⟨(d+1)/2,by omega⟩
    rcases h with h|h
    · exact dvd_mul_of_dvd_left ⟨_,h⟩ _
    exact dvd_mul_of_dvd_right ⟨_,h⟩ _
  omega

lemma tight_insert {S : Finset (Fin n)} {x : Fin n} (hx : x ∉ S) (hs : d < S.card)
    (h : (nbr G S x).ncard = d) : Tight d G (insert x S) ↔ Tight d G S := by
  unfold Tight
  rw [count_insert G hx,card_insert_of_notMem hx,Nat.mul_succ,h]
  have hh : d*(d+1) ≤ d*S.card := Nat.mul_le_mul_left d hs
  have := clique_size d
  omega

lemma tight_small {S : Finset (Fin n)} (hs : S.card = d+1) :
    Tight d G S ↔ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.Adj i j := by
  have ht : (edges ⊤ S).ncard = (d+1).choose 2 := by
    classical
    have a : (⊤ : SimpleGraph (Fin n)).comap (loc S) = ⊤ := by
      ext i j; exact not_congr (loc S).injective.eq_iff
    rw [card_edges,a,← Set.fintypeCard_eq_ncard,card_edgeSet,card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin,hs]
  have sub : edges G S ⊆ edges ⊤ S := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_edges,mem_edges]
      exact fun h => ⟨h.1,h.2.1,h.2.2.ne⟩
  have b := clique_size d
  unfold Tight
  rw [hs]
  constructor
  · intro h i hi j hj ne
    have e := Set.eq_of_subset_of_ncard_le sub (by omega)
    exact ((mem_edges G).mp (e.symm ▸ (mem_edges ⊤).mpr ⟨hi,hj,ne⟩)).2.2
  intro h
  have e : edges ⊤ S ⊆ edges G S := by
    intro e
    induction e using Sym2.inductionOn with
    | _ i j =>
      rw [mem_edges,mem_edges]
      exact fun g => ⟨g.1,g.2.1,h i g.1 j g.2.1 g.2.2⟩
  rw [Set.Subset.antisymm sub e,ht]
  omega
end Mantle

namespace Mantle
open Allocation Finset Module
variable {n m d : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
variable {p : Fin n → Fin d → ℝ}

def Bars (p : Fin n → Fin d → ℝ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  Submodule.span ℝ {v | ∃ i ∈ S, ∃ j ∈ S, G.Adj i j ∧ v = bar p i j}

lemma has_bar {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) (a : G.Adj i j) :
    bar p i j ∈ Bars p G S := Submodule.subset_span ⟨i,hi,j,hj,a,rfl⟩

lemma bars_le {L : Submodule ℝ (Vec n d)}
    (h : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → bar p i j ∈ L) : Bars p G S ≤ L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,j,hj,a,rfl⟩
  exact h i hi j hj a

lemma all_rank : finrank ℝ (Bars p G univ) = (rigidityMatrix G p).rank := by
  rw [rank_rows]
  have he : Bars p G univ = rows p G := by
    refine le_antisymm (bars_le (fun i _ j _ => rows_support G p i j)) ?_
    apply Submodule.span_le.mpr
    rintro _ ⟨e,rfl⟩
    rw [← bar_eq_row]
    exact has_bar (mem_univ _) (mem_univ _) e.property.2
  rw [he]

def restrictV (S : Finset (Fin n)) : Vec n d →ₗ[ℝ] Vec S.card d where
  toFun v z := v (loc S z.1,z.2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma restrict_bar (a b : Fin S.card) : restrictV S (bar p (loc S a) (loc S b)) =
    bar (p ∘ loc S) a b := by
  ext z
  simp [restrictV,bar,half,(loc S).injective.eq_iff]

def padV (f : Fin n → Fin S.card) : Vec S.card d →ₗ[ℝ] Vec n d where
  toFun v z := if z.1 ∈ S then v (f z.1,z.2) else 0
  map_add' := by intros; ext z; by_cases h : z.1 ∈ S <;> simp [h]
  map_smul' := by intros; ext z; by_cases h : z.1 ∈ S <;> simp [h]

lemma pad_bar {f : Fin n → Fin S.card} (hf : Function.LeftInverse f (loc S))
    (a b : Fin S.card) :
    padV (S := S) f (bar (p ∘ loc S) a b) = bar p (loc S a) (loc S b) := by
  ext ⟨i,j⟩
  by_cases h : i ∈ S
  · obtain ⟨c,rfl⟩ := exists_loc h
    simp [padV,h,hf c,bar,half,(loc S).injective.eq_iff]
  have hn (k : Fin S.card) : i ≠ loc S k := fun e => h (e.symm ▸ loc_mem S k)
  simp [padV,h,bar,half,hn]

theorem local_rank (hs : S.Nonempty) :
    finrank ℝ (Bars p G S) = (rigidityMatrix (G.comap (loc S)) (p ∘ loc S)).rank := by
  classical
  have : Nonempty (Fin S.card) := ⟨⟨0,card_pos.mpr hs⟩⟩
  let f := Function.invFun (loc S)
  have hf : Function.LeftInverse f (loc S) := Function.leftInverse_invFun (loc S).injective
  let L := Bars (p ∘ loc S) (G.comap (loc S)) univ
  rw [← all_rank]
  apply le_antisymm
  · have h : Bars p G S ≤ L.map (padV (S := S) f) := by
      apply bars_le
      intro i hi j hj a
      obtain ⟨u,rfl⟩ := exists_loc hi
      obtain ⟨v,rfl⟩ := exists_loc hj
      exact ⟨_,has_bar (mem_univ _) (mem_univ _)
        (show (G.comap (loc S)).Adj u v from a),pad_bar hf u v⟩
    exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)
  have h : L ≤ (Bars p G S).map (restrictV S) := by
    apply bars_le
    intro u _ v _ a
    exact ⟨_,has_bar (loc_mem S u) (loc_mem S v) (show G.Adj _ _ from a),restrict_bar u v⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)
end Mantle

namespace Mantle
open Allocation Module Finset
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {x : Fin n}
    {p : Fin n → Fin d → ℝ}

lemma rank_bound (hs : S.Nonempty) :
    finrank ℝ (Bars p G S) ≤ (edges G S).ncard := by
  rw [local_rank hs,card_edges]
  exact rank_le_edges _ _

lemma zero_at (hx : x ∉ S) {v : Vec n d} (hv : v ∈ Bars p G S) :
    ∀ j, v (x,j) = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,hi,j,hj,_,rfl⟩ := hv
    have hxi : x ≠ i := fun e => hx (e.symm ▸ hi)
    have hxj : x ≠ j := fun e => hx (e.symm ▸ hj)
    simp [bar,half,hxi,hxj]
  | zero => simp
  | add _ _ _ _ a b => intro j; simp [a j,b j]
  | smul _ _ _ h => intro j; simp [h j]

lemma gain_lower (hp : inGeneralPosition p) (hn : d < n) (hx : x ∉ S) :
    finrank ℝ (Bars p G S) + min d (nbr G S x).ncard ≤
      finrank ℝ (Bars p G (insert x S)) := by
  classical
  let L := Bars p G (insert x S)
  let B := (nbr G S x).toFinset
  have he (i) : i ∈ B ↔ G.Adj x i ∧ i ∈ S := Set.mem_toFinset
  have hr := projected_rank hp hn L x B (fun h => hx ((he _).mp h).2)
    (fun i hi => has_bar (mem_insert_self _ _) (mem_insert_of_mem ((he i).mp hi).2)
      ((he i).mp hi).1)
  rw [show B.card = (nbr G S x).ncard from (Set.ncard_eq_toFinset_card' (nbr G S x)).symm] at hr
  let f := atVertex L x
  have sub : Bars p G S ≤ L :=
    bars_le fun i hi j hj a => has_bar (mem_insert_of_mem hi) (mem_insert_of_mem hj) a
  have hs : Bars p G S ≤ (LinearMap.ker f).map L.subtype := by
    intro v hv
    refine ⟨⟨v,sub hv⟩,?_,rfl⟩
    apply LinearMap.mem_ker.mpr
    ext j
    simp [f,atVertex,zero_at hx hv j]
  have hb := Submodule.finrank_mono hs
  rw [Submodule.finrank_map_subtype_eq] at hb
  rw [add_comm]
  exact (Nat.add_le_add hr hb).trans f.finrank_range_add_finrank_ker.le

lemma gain_aux (B : Set (Fin n)) (h : ∀ i ∈ S, G.Adj x i → bar p x i ∈
    Bars p G S ⊔ Submodule.span ℝ (bar p x '' B)) :
    finrank ℝ (Bars p G (insert x S)) ≤ finrank ℝ (Bars p G S) + B.ncard := by
  classical
  let L := Bars p G S
  let K := Submodule.span ℝ (bar p x '' B)
  have he : Bars p G (insert x S) ≤ L ⊔ K := by
    apply bars_le
    intro i hi j hj a
    rcases mem_insert.mp hi with e|hi'
    · subst i
      exact h _ ((mem_insert.mp hj).resolve_left a.ne.symm) a
    rcases mem_insert.mp hj with e|hj'
    · subst j; rw [bar_comm]; exact h _ hi' a.symm
    exact (show L ≤ L ⊔ K from le_sup_left) (has_bar hi' hj' a)
  have hk : finrank ℝ K ≤ B.ncard :=
    (finrank_span_le_ncard _ (Set.toFinite _)).trans Set.ncard_image_le
  have hs := Submodule.finrank_sup_add_finrank_inf_eq L K
  exact (Submodule.finrank_mono he).trans
    ((Nat.le.intro hs).trans (Nat.add_le_add_left hk _))

lemma gain_upper :
    finrank ℝ (Bars p G (insert x S)) ≤ finrank ℝ (Bars p G S) + (nbr G S x).ncard := by
  apply gain_aux
  intro i hi a
  exact (show Submodule.span ℝ (bar p x '' nbr G S x) ≤ _ from le_sup_right)
    (Submodule.subset_span ⟨i,⟨a,hi⟩,rfl⟩)
end Mantle

namespace Mantle
open Allocation Module Finset
variable {n d : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {x : Fin n}
    {p : Fin n → Fin d → ℝ}

lemma top_gain (hp : inGeneralPosition p) (hx : x ∉ S) (hs : d < S.card) :
    finrank ℝ (Bars p ⊤ (insert x S)) ≤ finrank ℝ (Bars p ⊤ S) + d := by
  classical
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hs.le
  have hct : (T : Set (Fin n)).ncard = d := by simp [hc]
  let L := Bars p ⊤ S ⊔ Submodule.span ℝ (bar p x '' (T : Set (Fin n)))
  conv_rhs => rhs; rw [← hct]
  apply gain_aux
  intro y hy ne
  have hb (i : Fin n) (hi : i ∈ T) : bar p x i ∈ L :=
    (show Submodule.span ℝ (bar p x '' (T : Set (Fin n))) ≤ L from le_sup_right)
      (Submodule.subset_span ⟨i,hi,rfl⟩)
  by_cases h : y ∈ T
  · exact hb y h
  have hx' : x ∉ T := fun w => hx (ht w)
  have hxy : x ≠ y := ne
  apply clique_in hp (insert x (insert y T)) (by simp [hxy,hx',h,hc])
    x y (mem_insert_self _ _) (by simp) hxy L
  intro i hi j hj hij h1 h2
  rcases mem_insert.mp hi with rfl|a
  · apply hb
    exact (mem_insert.mp ((mem_insert.mp hj).resolve_left hij.symm)).resolve_left
      (fun e => h1 ⟨rfl,e⟩)
  rcases mem_insert.mp hj with rfl|b
  · rw [bar_comm]
    exact hb _ ((mem_insert.mp a).resolve_left (fun e => h2 ⟨e,rfl⟩))
  have hsub : insert y T ⊆ S := insert_subset hy ht
  exact (show Bars p ⊤ S ≤ L from le_sup_left)
    (has_bar (hsub a) (hsub b) hij)

lemma max_rank (hp : inGeneralPosition p) (hs : d < S.card) :
    finrank ℝ (Bars p G S) ≤ d*S.card - (d+1).choose 2 := by
  have sub : Bars p G S ≤ Bars p ⊤ S := bars_le fun _ hi _ hj a =>
    has_bar hi hj a.ne
  apply (Submodule.finrank_mono sub).trans
  clear sub
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S.card = d+1
    · have ht := (tight_small (⊤ : SimpleGraph (Fin n)) e).mpr (fun _ _ _ _ ne => ne)
      exact (rank_bound (card_pos.mp (by omega))).trans ht.le
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    have hsmall : d < (S.erase x).card := by rw [card_erase_of_mem hx];omega
    have h := ih (S.erase x) (erase_ssubset hx) hsmall
    have k := top_gain hp (notMem_erase _ _) hsmall
    rw [insert_erase hx] at k
    have hmul : d*S.card = d*(S.erase x).card + d := by
      rw [← Nat.mul_succ,card_erase_of_mem hx]
      congr 1
      omega
    have ha : d*(d+1) ≤ d*(S.erase x).card := Nat.mul_le_mul_left d hsmall
    have := clique_size d
    omega

lemma min_degree (hp : inGeneralPosition p) (xs : x ∈ S) (hs : d+1 < S.card)
    (h : finrank ℝ (Bars p G S) = d*S.card - (d+1).choose 2) :
    d ≤ (nbr G S x).ncard := by
  have hne : nbr G (S.erase x) x = nbr G S x := by
    ext i
    change (G.Adj x i ∧ i ∈ S.erase x) ↔ (G.Adj x i ∧ i ∈ S)
    rw [mem_erase]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.ne.symm,h.2⟩⟩
  have he : d < (S.erase x).card := by rw [card_erase_of_mem xs];omega
  have a := max_rank (G := G) hp he
  have b := gain_upper (p := p) (G := G) (S := S.erase x) (x := x)
  rw [insert_erase xs,hne] at b
  have hmul : d*S.card = d*(S.erase x).card+d := by
    rw [← Nat.mul_succ,card_erase_of_mem xs]
    congr 1
    omega
  have hc := clique_size d
  have ha : d*(d+1) ≤ d*(S.erase x).card := Nat.mul_le_mul_left d he
  omega
end Mantle

namespace Mantle
open Allocation Finset
variable {n d : ℕ} {S : Finset (Fin n)} {G : SimpleGraph (Fin n)}
    {R : Fin n → Fin n → Prop} {x : Fin n}

def Wet (d : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ R, ClosedOn d S R → (∀ i ∈ S, ∀ j ∈ S, G.Adj i j → R i j) →
    ∀ i ∈ S, ∀ j ∈ S, R i j

lemma shrink (hr : ClosedOn d S R) {T : Finset (Fin n)} (ht : T ⊆ S) :
    ClosedOn d T R := ⟨hr.diag,fun h => hr.symm h,fun W h => hr.step W (h.trans ht)⟩

lemma wet_path (hu : S.Nonempty) :
    Wet d G S ↔ Relation.ReflTransGen (completesClique d) (G.comap (loc S)) ⊤ := by
  classical
  constructor
  · intro hc
    have : Nonempty (Fin S.card) := ⟨⟨0,card_pos.mpr hu⟩⟩
    let f := Function.invFun (loc S)
    have hf : Function.LeftInverse f (loc S) := Function.leftInverse_invFun (loc S).injective
    obtain ⟨H,path,cl⟩ := maximal_path (G.comap (loc S)) d
    have he : H = ⊤ := by
      apply top_unique
      intro i j hij
      have h := hc _ (pull_closed cl f hf) (by
        intro a ha b hb h
        obtain ⟨u,rfl⟩ := exists_loc ha
        obtain ⟨v,rfl⟩ := exists_loc hb
        rw [hf u,hf v]
        exact .inr (path_le path (show (G.comap (loc S)).Adj u v from h)))
        _ (loc_mem S i) _ (loc_mem S j)
      rw [hf i,hf j] at h
      exact h.resolve_left hij
    rw [he] at path
    exact path
  intro path R hr ha i hi j hj
  have hcl : ClosedOn d univ (fun a b => R (loc S a) (loc S b)) := by
    refine ⟨fun _ => hr.diag _,fun h => hr.symm h,?_⟩
    intro W _ hw x hx y hy ne h
    apply hr.step (W.image (loc S)) (by
      intro k hk; obtain ⟨a,_,rfl⟩ := mem_image.mp hk; exact loc_mem _ _)
      ((card_image_of_injective W (loc S).injective).trans hw)
      _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) ((loc S).injective.ne ne)
    intro a ha b hb ab e g
    obtain ⟨a,haW,rfl⟩ := mem_image.mp ha
    obtain ⟨b,hbW,rfl⟩ := mem_image.mp hb
    exact h a haW b hbW (fun eq => ab (congrArg _ eq))
      (fun v => e (v.imp (congrArg _) (congrArg _))) (fun v => g (v.imp (congrArg _) (congrArg _)))
  obtain ⟨a,rfl⟩ := exists_loc hi
  obtain ⟨b,rfl⟩ := exists_loc hj
  by_cases e : a = b
  · subst b; exact hr.diag _
  exact closed_path (G := G.comap (loc S)) (H := ⊤) hcl
    (fun i j h => ha _ (loc_mem S i) _ (loc_mem S j) h) path a b e

end Mantle

namespace Plane
open Finset Filter Topology Module
abbrev Pt := Fin 2 → ℝ
abbrev Space := Pt × ℝ
variable {n : ℕ}

lemma avoid (p : Fin n → Pt) : ∃ a : Pt, ∀ T : Finset (Fin n), T.card ≤ 2 →
    (a,(1:ℝ)) ∉ Submodule.span ℝ ((fun i => (p i,(1:ℝ))) '' (T : Set (Fin n))) := by
  classical
  let I := {T : Finset (Fin n) // T.card ≤ 2}
  let b := fun i => (p i,(1:ℝ))
  let L := fun i : I => Submodule.span ℝ (b '' (i.val : Set (Fin n)))
  let U := fun i : I => (L i : Set Space)ᶜ
  have op (i : I) : IsOpen (U i) := (L i).closed_of_finiteDimensional.isOpen_compl
  have dense (i : I) : Dense (U i) := by
    have h : L i ≠ ⊤ := by
      intro e
      have a : finrank ℝ (L i) ≤ 2 :=
        (finrank_span_le_ncard _ (Set.toFinite _)).trans
          ((Set.ncard_image_le (Set.toFinite _)).trans (by simpa using i.property))
      rw [e] at a
      simp [Pt,finrank_prod] at a
    obtain ⟨v,hv⟩ := SetLike.exists_notMem_of_ne_top (L i) h rfl
    intro x
    by_cases hx : x ∈ L i
    · rw [mem_closure_iff]
      intro V ho hxv
      have c : Continuous (fun t : ℝ => x + t • v) := by fun_prop
      have ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), x + t • v ∈ V :=
        c.continuousAt.continuousWithinAt (ho.mem_nhds (by simpa using hxv))
      obtain ⟨t,ht,ne⟩ := (ev.and self_mem_nhdsWithin).exists
      refine ⟨_,ht,?_⟩
      intro hy
      exact hv (((L i).smul_mem_iff (show t ≠ 0 from ne)).mp
        (((L i).add_mem_iff_right hx).mp hy))
    exact subset_closure (show x ∈ U i from hx)
  have d := dense_iInter_of_isOpen op dense
  obtain ⟨w,nw,hw⟩ := d.inter_open_nonempty {w : Space | w.2 ≠ 0}
    (isOpen_ne_fun continuous_snd continuous_const) ⟨(0,1),one_ne_zero⟩
  have ne : w.2 ≠ 0 := nw
  refine ⟨w.2⁻¹ • w.1,fun T ht h => ?_⟩
  have eq : (w.2⁻¹ • w.1,(1:ℝ)) = w.2⁻¹ • w := by
    ext <;> simp [ne]
  rw [eq] at h
  exact (Set.mem_iInter.mp hw ⟨T,ht⟩) (((L ⟨T,ht⟩).smul_mem_iff (inv_ne_zero ne)).mp h)

def GP (p : Fin n → Pt) (S : Finset (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), T ⊆ S → T.card ≤ 3 →
    LinearIndepOn ℝ (fun i => (p i,(1:ℝ))) (T : Set (Fin n))

lemma equiv_gp (p : Fin n → Pt) (T : Finset (Fin n)) :
    AffineIndependent ℝ (fun i : T => p i.val) ↔
    LinearIndepOn ℝ (fun i => (p i,(1:ℝ))) (T : Set (Fin n)) := by
  change _ ↔ LinearIndependent ℝ (fun i : T => (p i.val,(1:ℝ)))
  rw [affineIndependent_iff_of_fintype,Fintype.linearIndependent_iff]
  constructor
  · intro h w he
    have hz : ∑ i, w i = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd he
    apply h w hz
    rw [weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hz (0 : Pt)]
    simpa [Prod.fst_sum,weightedVSubOfPoint_apply] using congrArg Prod.fst he
  intro h w hz he
  rw [weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hz (0 : Pt)] at he
  apply h w
  apply Prod.ext
  · simpa [Prod.fst_sum,weightedVSubOfPoint_apply] using he
  simpa [Prod.snd_sum] using hz

end Plane

namespace Plane
open Finset
variable {n : ℕ} {p : Fin n → Pt} {S : Finset (Fin n)}

lemma grow (gp : GP p S) (x : Fin n) :
    ∃ q : Fin n → Pt, GP q (insert x S) ∧ ∀ i ∈ S, q i = p i := by
  classical
  by_cases hx : x ∈ S
  · exact ⟨p,by rwa [insert_eq_of_mem hx],fun _ _ => rfl⟩
  obtain ⟨v,hv⟩ := avoid p
  let q := Function.update p x v
  have same : ∀ i ∈ S, q i = p i := fun i hi =>
    Function.update_of_ne (show i ≠ x from fun h => hx (h ▸ hi)) _ _
  refine ⟨q,?_,same⟩
  intro T ht hc
  let U := T.erase x
  have sub : U ⊆ S := fun i hi => (mem_insert.mp (ht (mem_erase.mp hi).2)).resolve_left
    (mem_erase.mp hi).1
  have eq : Set.EqOn (fun i => (p i,(1:ℝ))) (fun i => (q i,(1:ℝ))) (U : Set (Fin n)) :=
    fun i hi => Prod.ext (same i (sub hi)).symm rfl
  have li := (gp U sub ((card_le_card (erase_subset _ _)).trans hc)).congr eq
  by_cases e : x ∈ T
  · have he : (q x,(1:ℝ)) ∉ Submodule.span ℝ ((fun i => (q i,(1:ℝ))) '' (U : Set (Fin n))) := by
      rw [← eq.image_eq,show q x = v by simp [q]]
      exact hv U (by unfold U; rw [card_erase_of_mem e]; omega)
    have a := li.insert (x := x) he
    rw [← coe_insert,show insert x U = T from insert_erase e] at a
    exact a
  rwa [show U = T from erase_eq_of_notMem e] at li

theorem extend (gp : GP p S) : ∃ q : Fin n → Pt, GP q univ ∧ ∀ i ∈ S, q i = p i := by
  suffices h : ∀ T : Finset (Fin n), ∃ q : Fin n → Pt,
      GP q (S ∪ T) ∧ ∀ i ∈ S, q i = p i by simpa [show S ∪ univ = univ by ext; simp] using h univ
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨p,by simpa using gp,fun _ _ => rfl⟩
  | @insert x T _ ih =>
    obtain ⟨q,hq,eq⟩ := ih
    obtain ⟨r,hr,er⟩ := grow hq x
    rw [union_insert]
    exact ⟨r,hr,fun i hi => (er i (mem_union_left _ hi)).trans (eq i hi)⟩

lemma gp_exists (n : ℕ) : ∃ p : Fin n → Pt, GP p univ := by
  have h : GP (0 : Fin n → Pt) ∅ := by
    intro T ht _
    rw [subset_empty.mp ht,coe_empty]
    exact linearIndepOn_empty _ _
  obtain ⟨p,hp,_⟩ := extend h
  exact ⟨p,hp⟩

end Plane

namespace Plane
open Finset
variable {m n : ℕ}

lemma extend_along [Nonempty (Fin m)] (f : Fin m → Fin n) (inj : Function.Injective f)
    (p : Fin m → Pt) (hp : ∀ T : Finset (Fin m), T.card ≤ 3 →
      AffineIndependent ℝ (fun i : T => p i.val)) :
    ∃ q : Fin n → Pt, GP q univ ∧ p = q ∘ f := by
  classical
  let g := Function.invFun f
  have inv : Function.LeftInverse g f := Function.leftInverse_invFun inj
  let S := univ.image f
  have re (i) (hi : i ∈ S) : f (g i) = i := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    rw [inv a]
  have h : GP (p ∘ g) S := by
    intro T ht hc
    let e : T → ↥(T.image g) := fun a => ⟨g a,mem_image_of_mem _ a.property⟩
    have li := (equiv_gp p (T.image g)).mp (hp _ (card_image_le.trans hc))
    apply LinearIndependent.comp (show LinearIndependent ℝ
      (fun i : ↥(T.image g) => (p i.val,(1:ℝ))) from li) e
    intro a b eq
    apply Subtype.ext
    have v := congrArg f (show g a = g b from congrArg Subtype.val eq)
    rwa [re _ (ht a.property),re _ (ht b.property)] at v
  obtain ⟨q,hq,eq⟩ := extend h
  refine ⟨q,hq,?_⟩
  funext i
  change p i = q (f i)
  rw [eq _ (mem_image_of_mem f (mem_univ i)),Function.comp_apply,inv i]
end Plane

namespace Plane
open Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)}

structure Cut (G : SimpleGraph (Fin n)) (U V : Finset (Fin n)) : Prop where
  cover : U ∪ V = univ
  meet : (U ∩ V).card = 2
  left : U.card < n
  right : V.card < n
  within : ∀ i j, G.Adj i j → (i ∈ U ∧ j ∈ U) ∨ (i ∈ V ∧ j ∈ V)

lemma Cut.flip {U V : Finset (Fin n)} (h : Cut G U V) : Cut G V U :=
  ⟨by rw [union_comm,h.cover],by rw [inter_comm,h.meet],h.right,h.left,
    fun i j e => (h.within i j e).symm⟩

lemma Cut.sizes {U V : Finset (Fin n)} (h : Cut G U V) :
    n + 2 = U.card + V.card ∧ 3 ≤ U.card ∧ 3 ≤ V.card := by
  have a := card_union_add_card_inter U V
  rw [h.cover,h.meet,card_univ,Fintype.card_fin] at a
  have b := h.left
  have c := h.right
  omega

lemma cut_exists (hn : 4 ≤ n) (h : ¬ highConnectivity G 2) : ∃ U V, Cut G U V := by
  classical
  unfold highConnectivity at h
  push Not at h
  obtain ⟨S,A,B,hs,⟨a,ha⟩,⟨b,hb⟩,dis,cover,apart⟩ := h
  have pa : a ∉ S := (mem_sdiff.mp (cover ▸ mem_union_left B ha : a ∈ univ \ S)).2
  have pb : b ∉ S := (mem_sdiff.mp (cover ▸ mem_union_right A hb : b ∈ univ \ S)).2
  have ab : a ≠ b := fun e => disjoint_left.mp dis ha (e.symm ▸ hb)
  obtain ⟨T,st,sub,ct⟩ := exists_subsuperset_card_eq (t := ({a,b} : Finset (Fin n))ᶜ)
    (s := S) (by
      intro i hi
      simp only [mem_compl,mem_insert,mem_singleton]
      grind) hs (by rw [card_compl,Fintype.card_fin];simp [ab];omega)
  have nt : a ∉ T := fun he => (mem_compl.mp (sub he)) (by simp)
  have mt : b ∉ T := fun he => (mem_compl.mp (sub he)) (by simp)
  have all (i : Fin n) : i ∈ T ∨ i ∈ A ∨ i ∈ B := by
    by_cases e : i ∈ S
    · exact .inl (st e)
    exact .inr (mem_union.mp (cover.symm ▸ mem_sdiff.mpr ⟨mem_univ _,e⟩))
  refine ⟨A ∪ T,B ∪ T,?_,?_,?_,?_,?_⟩
  · ext i
    specialize all i
    simp only [mem_union,mem_univ]
    tauto
  · have eq : (A ∪ T) ∩ (B ∪ T) = T := by
      ext i
      simp only [mem_union,mem_inter]
      have hh : i ∈ A → i ∈ B → False := fun ha hb => disjoint_left.mp dis ha hb
      tauto
    rwa [eq]
  · have ne : b ∉ A ∪ T := fun e => disjoint_left.mp dis ((mem_union.mp e).resolve_right mt) hb
    simpa using card_lt_card (ssubset_univ_iff.mpr (fun (e : A ∪ T = univ) => ne (by rw [e]; exact mem_univ _)))
  · have ne : a ∉ B ∪ T := fun e => disjoint_left.mp dis ha ((mem_union.mp e).resolve_right nt)
    simpa using card_lt_card (ssubset_univ_iff.mpr (fun (e : B ∪ T = univ) => ne (by rw [e]; exact mem_univ _)))
  intro i j e
  have ai := all i
  have aj := all j
  have h1 : i ∈ A → j ∈ B → False := fun l r => apart i l j r e
  have h2 : j ∈ A → i ∈ B → False := fun l r => apart j l i r e.symm
  simp only [mem_union]
  tauto

end Plane

namespace Plane
open Allocation Mantle Finset SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)} {U V : Finset (Fin n)} {x y : Fin n}

def fillPair (G : SimpleGraph (Fin n)) (x y : Fin n) :=
  G ⊔ SimpleGraph.fromRel (fun i j => i = x ∧ j = y)

lemma pair_adj (ne : x ≠ y) {i j : Fin n} :
    (fillPair G x y).Adj i j ↔ G.Adj i j ∨ (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
  simp only [fillPair,sup_adj,SimpleGraph.fromRel_adj]
  grind

lemma pair_edges (ne : x ≠ y) (hx : x ∈ V) (hy : y ∈ V) :
    edges (fillPair G x y) V = insert s(x,y) (edges G V) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [mem_edges,pair_adj ne,Set.mem_insert_iff,Sym2.eq_iff,mem_edges]
    grind

lemma cross_edges (h : Cut G U V) : edges G U ∪ edges G V = G.edgeSet := by
  ext e
  induction e using Sym2.inductionOn with
  | _ i j =>
    rw [Set.mem_union,mem_edges,mem_edges]
    change _ ↔ G.Adj i j
    constructor
    · rintro (⟨_,_,a⟩|⟨_,_,a⟩) <;> exact a
    intro a
    exact (h.within i j a).imp (fun u => ⟨u.1,u.2,a⟩) (fun v => ⟨v.1,v.2,a⟩)

open scoped Classical in
lemma common_edges (e : U ∩ V = {x,y}) :
    edges G U ∩ edges G V = if G.Adj x y then {s(x,y)} else ∅ := by
  classical
  ext z
  induction z using Sym2.inductionOn with
  | _ i j =>
    have me (a) : a ∈ U ∧ a ∈ V ↔ a = x ∨ a = y := by
      rw [← mem_inter,e,mem_insert,mem_singleton]
    rw [Set.mem_inter_iff,mem_edges,mem_edges]
    split_ifs with he
    · rw [Set.mem_singleton_iff,Sym2.eq_iff]
      have rev := he.symm
      have ni : ¬G.Adj i i := G.loopless.irrefl _
      have nj : ¬G.Adj j j := G.loopless.irrefl _
      specialize me i
      have mj : j ∈ U ∧ j ∈ V ↔ j = x ∨ j = y := by rw [← mem_inter,e,mem_insert,mem_singleton]
      grind
    · have mi := me i
      have mj := me j
      simp only [Set.notMem_empty,iff_false]
      rintro ⟨⟨iu,ju,a⟩,iv,jv,_⟩
      have ne := a.ne
      have rev := a.symm
      grind

lemma counts (h : Cut G U V) (ne : x ≠ y) (e : U ∩ V = {x,y}) :
    (edges G U).ncard + (edges (fillPair G x y) V).ncard = G.edgeSet.ncard + 1 := by
  classical
  have hx : x ∈ V := (mem_inter.mp (show x ∈ U ∩ V by simp [e])).2
  have hy : y ∈ V := (mem_inter.mp (show y ∈ U ∩ V by simp [e])).2
  have q := Set.ncard_union_add_ncard_inter (edges G U) (edges G V)
  rw [cross_edges h,common_edges e] at q
  rw [pair_edges ne hx hy]
  by_cases a : G.Adj x y
  · have m : s(x,y) ∈ edges G V := (mem_edges _).mpr ⟨hx,hy,a⟩
    rw [Set.insert_eq_of_mem m]
    simpa [a] using q.symm
  have m : s(x,y) ∉ edges G V := fun he => a ((mem_edges _).mp he).2.2
  rw [Set.ncard_insert_of_notMem m,← add_assoc]
  simp [a] at q
  omega
end Plane

namespace Plane
open Finset Allocation Mantle Module
variable {n : ℕ} {G : SimpleGraph (Fin n)} {U V : Finset (Fin n)} {x y : Fin n}
    {p : Fin n → Pt}

def target (U : Finset (Fin n)) := 2*U.card-3

lemma plus (h : Cut G U V) : target U + target V = 2*n-3+1 := by
  obtain ⟨a,b,c⟩ := h.sizes
  unfold target
  omega

lemma upper (hp : inGeneralPosition p) (hu : 3 ≤ U.card) :
    finrank ℝ (Bars p G U) ≤ target U := max_rank hp hu

lemma two (_h : Cut G U V) (e : U ∩ V = {x,y}) :
    x ∈ U ∧ x ∈ V ∧ y ∈ U ∧ y ∈ V := by
  have a := mem_inter.mp (show x ∈ U ∩ V by simp [e])
  have b := mem_inter.mp (show y ∈ U ∩ V by simp [e])
  exact ⟨a.1,a.2,b⟩

lemma rank_sum (h : Cut G U V) (hr : rankRigid G p) :
    2*n-3 ≤ finrank ℝ (Bars p G U) + finrank ℝ (Bars p G V) := by
  have le : Bars p G univ ≤ Bars p G U ⊔ Bars p G V := by
    apply bars_le
    intro i _ j _ a
    rcases h.within i j a with ⟨iu,ju⟩|⟨iv,jv⟩
    · exact Submodule.mem_sup_left (has_bar iu ju a)
    exact Submodule.mem_sup_right (has_bar iv jv a)
  have r := Submodule.finrank_mono le
  have t : finrank ℝ (Bars p G univ) = 2*n-3 := all_rank.trans hr
  rw [t] at r
  have := Submodule.finrank_sup_add_finrank_inf_eq (Bars p G U) (Bars p G V)
  omega

lemma bar_nonzero (hp : inGeneralPosition p) (ne : x ≠ y) : bar p x y ≠ 0 := by
  intro he
  have eq : p x = p y := by
    funext j
    have e := congrFun he (x,j)
    simpa [bar,half,ne,sub_eq_zero] using e
  let T : Finset (Fin n) := {x,y}
  have hi := (hp T (by simp [T,ne])).injective
  have z : (⟨x,by simp [T]⟩ : T) = ⟨y,by simp [T]⟩ := hi eq
  exact ne (congrArg Subtype.val z)

lemma both (h : Cut G U V) (e : U ∩ V = {x,y}) (ne : x ≠ y)
    (hr : rankRigid G p) (hp : inGeneralPosition p) :
    finrank ℝ (Bars p (fillPair G x y) U) = target U ∧
    finrank ℝ (Bars p (fillPair G x y) V) = target V := by
  let H := fillPair G x y
  let A := Bars p H U
  let B := Bars p H V
  obtain ⟨xu,xv,yu,yv⟩ := two h e
  have a : H.Adj x y := (pair_adj ne).mpr (.inr (.inl ⟨rfl,rfl⟩))
  have pos : 1 ≤ finrank ℝ (A ⊓ B : Submodule ℝ (Vec n 2)) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro zero
    have m : bar p x y ∈ (A ⊓ B : Submodule ℝ (Vec n 2)) :=
      ⟨has_bar xu yu a,has_bar xv yv a⟩
    rw [zero] at m
    exact bar_nonzero hp ne m
  have le : Bars p G univ ≤ A ⊔ B := by
    apply bars_le
    intro i _ j _ ij
    have m : H.Adj i j := (pair_adj ne).mpr (.inl ij)
    rcases h.within i j ij with ⟨iu,ju⟩|⟨iv,jv⟩
    · exact Submodule.mem_sup_left (has_bar iu ju m)
    exact Submodule.mem_sup_right (has_bar iv jv m)
  have r := Submodule.finrank_mono le
  rw [show finrank ℝ (Bars p G univ) = 2*n-3 from all_rank.trans hr] at r
  have u : finrank ℝ A ≤ target U := upper hp h.sizes.2.1
  have v : finrank ℝ B ≤ target V := upper hp h.sizes.2.2
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  have tot := plus h
  change finrank ℝ A = target U ∧ finrank ℝ B = target V
  omega
end Plane

namespace Plane
open Finset Allocation Mantle Module
variable {n : ℕ} {G : SimpleGraph (Fin n)} {U V : Finset (Fin n)} {x y : Fin n}

def Strong (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  (edges G S).ncard = target S ∧ ∀ p : Fin n → Pt, inGeneralPosition p →
    finrank ℝ (Bars p G S) = target S

def Rigid (G : SimpleGraph (Fin n)) : Prop :=
  ∀ p : Fin n → Pt, inGeneralPosition p → rankRigid G p

lemma gp_realize (n : ℕ) : ∃ p : Fin n → Pt, inGeneralPosition p := by
  obtain ⟨p,hp⟩ := gp_exists n
  exact ⟨p,fun T ht => (equiv_gp p T).mpr (hp T (subset_univ _) ht)⟩

lemma first (h : Cut G U V) (r : Rigid G) :
    target U ≤ (edges G U).ncard ∨ target V ≤ (edges G V).ncard := by
  obtain ⟨p,hp⟩ := gp_realize n
  have a := rank_sum h (r p hp)
  have b := rank_bound (G := G) (p := p) (card_pos.mp (show 0 < U.card from
    lt_of_lt_of_le (by decide : 0 < 3) h.sizes.2.1))
  have c := rank_bound (G := G) (p := p) (card_pos.mp (show 0 < V.card from
    lt_of_lt_of_le (by decide : 0 < 3) h.sizes.2.2))
  have := plus h
  omega

lemma choose_sides (h : Cut G U V) (e : U ∩ V = {x,y}) (ne : x ≠ y)
    (r : Rigid G) (hc : G.edgeSet.ncard = 2*n-3)
    (hU : target U ≤ (edges G U).ncard) :
    Strong G U ∧ Strong (fillPair G x y) V := by
  obtain ⟨p,hp⟩ := gp_realize n
  let H := fillPair G x y
  have cv : target V ≤ (edges H V).ncard := by
    rw [← (both h e ne (r p hp) hp).2]
    exact rank_bound (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) h.sizes.2.2))
  have c := counts h ne e
  rw [hc,← plus h] at c
  change (edges G U).ncard + (edges H V).ncard = _ at c
  refine ⟨⟨by omega,?_⟩,⟨show (edges H V).ncard = target V by omega,
    fun q hq => (both h e ne (r q hq) hq).2⟩⟩
  intro q hq
  by_cases a : G.Adj x y
  · have eq : H = G := by
      ext i j
      rw [show H = fillPair G x y from rfl,pair_adj ne]
      have rev := a.symm
      grind
    rw [← eq]
    exact (both h e ne (r q hq) hq).1
  have b := rank_bound (G := G) (p := q)
    (card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) h.sizes.2.2))
  obtain ⟨_,xv,_,yv⟩ := two h e
  have edge : (edges H V).ncard = (edges G V).ncard + 1 := by
    unfold H
    rw [pair_edges ne xv yv,Set.ncard_insert_of_notMem
      (show s(x,y) ∉ edges G V from fun m => a ((mem_edges _).mp m).2.2)]
  have t := plus h
  have k := rank_sum h (r q hq)
  exact le_antisymm (upper hq h.sizes.2.1) (by omega)

lemma local_strong (h : Strong G U) (hu : U.Nonempty) :
    (G.comap (loc U)).edgeSet.ncard = 2*U.card-3 ∧ Rigid (G.comap (loc U)) := by
  have : Nonempty (Fin U.card) := ⟨⟨0,card_pos.mpr hu⟩⟩
  refine ⟨(card_edges G U).symm.trans h.1,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := extend_along (loc U) (loc U).injective p hp
  exact (local_rank hu).symm.trans (h.2 q fun T ht =>
    (equiv_gp q T).mpr (hq T (subset_univ _) ht))
end Plane

namespace Plane
open Allocation Mantle Finset
variable {n : ℕ} {G : SimpleGraph (Fin n)} {U V : Finset (Fin n)} {x y : Fin n}

abbrev Sat (G : SimpleGraph (Fin n)) :=
  Relation.ReflTransGen (completesClique 2) G ⊤

lemma join (h : Cut G U V) (e : U ∩ V = {x,y}) (ne : x ≠ y)
    (u : Wet 2 G U) (v : Wet 2 (fillPair G x y) V) : Sat G := by
  obtain ⟨H,path,cl⟩ := maximal_path G 2
  let R := fun i j => i = j ∨ H.Adj i j
  have g : ∀ i j, G.Adj i j → R i j := fun _ _ a => .inr (path_le path a)
  have cu := u R (shrink cl (subset_univ _)) (fun i _ j _ => g i j)
  have cv : ∀ i ∈ V, ∀ j ∈ V, R i j := by
    apply v R (shrink cl (subset_univ _))
    intro i _ j _ a
    obtain ⟨xu,_,yu,_⟩ := two h e
    rcases (pair_adj ne).mp a with a|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact g i j a
    · exact cu _ xu _ yu
    exact cu _ yu _ xu
  have each (i j) (hj : j ∈ U ∩ V) : R i j := by
    rcases mem_union.mp (show i ∈ U ∪ V by rw [h.cover]; exact mem_univ _) with a|b
    · exact cu _ a _ (mem_inter.mp hj).1
    exact cv _ b _ (mem_inter.mp hj).2
  have top : H = ⊤ := by
    apply top_unique
    intro i j ij
    exact (attach cl (subset_univ (U ∩ V)) h.meet (fun a _ => each a)
      (mem_univ i) (mem_univ j) (each i) (each j)).resolve_left ij
  rw [top] at path
  exact path

lemma by_cut (h : Cut G U V) (r : Rigid G) (hc : G.edgeSet.ncard = 2*n-3)
    (a : target U ≤ (edges G U).ncard)
    (ih : ∀ m < n, 3 ≤ m → ∀ J : SimpleGraph (Fin m),
      J.edgeSet.ncard = 2*m-3 → Rigid J → Sat J) : Sat G := by
  obtain ⟨x,y,ne,e⟩ := card_eq_two.mp h.meet
  obtain ⟨s,t⟩ := choose_sides h e ne r hc a
  obtain ⟨_,hu,hv⟩ := h.sizes
  have nonU := card_pos.mp (show 0 < U.card by omega)
  have nonV := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨cu,ru⟩ := local_strong s nonU
  obtain ⟨cv,rv⟩ := local_strong t nonV
  exact join h e ne ((wet_path nonU).mpr (ih _ h.left hu _ cu ru))
    ((wet_path nonV).mpr (ih _ h.right hv _ cv rv))

theorem converse (n : ℕ) (hn : 3 ≤ n) (G : SimpleGraph (Fin n))
    (hc : G.edgeSet.ncard = 2*n-3) (r : Rigid G) : Sat G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases eq : n = 3
    · have c : (univ : Finset (Fin n)).card = 2 + 1 := by simp [eq]
      have t : Tight 2 G univ := by
        unfold Tight
        rw [univ_edges,card_univ,Fintype.card_fin]
        exact hc
      have top : G = ⊤ := top_unique fun i j e =>
        (tight_small G c).mp t i (mem_univ _) j (mem_univ _) e
      subst G
      exact .refl
    have hn4 : 4 ≤ n := by omega
    obtain ⟨U,V,h⟩ := cut_exists hn4
      (OrthoRep.separate (k := n-3) (d := 2) (by omega) (by omega) hc r)
    rcases first h r with a|a
    · exact by_cut h r hc a ih
    exact by_cut h.flip r hc a ih

end Plane
