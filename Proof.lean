import Mathlib

namespace PM616
open Finset

def cover {n : ℕ} (H : Finset (Finset (Fin n))) (x : ℝ) : Prop :=
  ∃ T : Finset (Fin n), (T.card : ℝ) ≤ x ∧ ∀ F ∈ H, ∃ v ∈ T, v ∈ F
def local1 {n : ℕ} (H : Finset (Finset (Fin n))) (r : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ 3*r-3 → ∃ T : Finset (Fin n), T.card ≤ 1 ∧
    ∀ F ∈ H.filter (fun F => F ⊆ S), ∃ v ∈ T, v ∈ F
def sparse {n : ℕ} (H : Finset (Finset (Fin n))) (r : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ 3*r/5 → ∀ D ⊆ S, D.card ≤ r/56 →
    ∃ F ∈ H, Disjoint F D ∧ 250*(F ∩ S).card ≤ 99*r
def compress {n : ℕ} (H : Finset (Finset (Fin n))) (r : ℕ) : Prop :=
  ∀ (A : Finset (Fin n)), A ∈ H → ∀ B ∈ H, ∀ (S D : Finset (Fin n)) (t b u m : ℕ),
  0 < m → D.card ≤ u → (A ∩ B).card ≤ t+u → m*(2*u) ≤ (A ∩ B).card →
  (∀ E ∈ H, ∀ G ∈ H, b ≤ (E ∩ G).card) → ¬ cover H (t:ℝ) →
  ∃ F ∈ H, Disjoint F D ∧ (F ∩ (A ∩ B)).card ≤ 2*u ∧
    m * ((F ∩ S) \ (A ∪ B)).card ≤ S.card+m^2*(r-5*b+4*u+3)
def core {n : ℕ} (H : Finset (Finset (Fin n))) (r L : ℕ) : Prop :=
  let b := r/5
  let e := r/L
  let live := fun (X : Finset (Fin n)) => ∀ S : Finset (Fin n), S.card ≤ 10*r →
    ∃ F ∈ H, ((F ∩ S) \ X).card ≤ e
  (∀ F ∈ H, ∀ G ∈ H, b ≤ (F ∩ G).card + e) ∧
  (¬ cover H ((b-e : ℕ) : ℝ)) ∧
  ∃ P Q R : Finset (Fin n), P.card = b ∧ Q.card = b ∧ R.card = b ∧
    Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R ∧
    live (P ∪ Q) ∧ live (P ∪ R) ∧ live (Q ∪ R)
def system {n : ℕ} (r M : ℕ) : Prop :=
  let b := r/5
  let e := r/M
  ∃ (P Q R Y : Finset (Fin n)) (V : Finset (Finset (Fin n))),
    P.card = b ∧ Q.card = b ∧ R.card = b ∧
    Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R ∧
    250*(Y ∩ (P ∪ Q ∪ R)).card ≤ 99*r ∧
    (∀ F ∈ V, b ≤ (F ∩ Y).card + e) ∧
    (∀ F ∈ V, ∀ G ∈ V, b ≤ (F ∩ G).card + e) ∧
    ∀ X ∈ ({P ∪ Q, P ∪ R, Q ∪ R} : Finset (Finset (Fin n))), X ∈ V ∧
      ∀ U ⊆ X, U.card = b → ∃ W : Finset (Fin n), W.card = b ∧ Disjoint W X ∧
        U ∪ W ∈ V ∧ (X \ U) ∪ W ∈ V

def Live {n : ℕ} (H : Finset (Finset (Fin n))) (r δ : ℕ) (X : Finset (Fin n)) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ 2*r → ∃ F ∈ H, ((F ∩ S) \ X).card ≤ δ

def Good {n : ℕ} (H : Finset (Finset (Fin n))) (b e : ℕ) : Prop :=
  ∀ F ∈ H, ∀ G ∈ H, b ≤ (F ∩ G).card + e

def Uniform {n : ℕ} (H : Finset (Finset (Fin n))) (r : ℕ) : Prop :=
  ∀ F ∈ H, F.card = r

end PM616

namespace PM616
open Finset

theorem start_missing {n b e : ℕ} {U F A : Finset (Fin n)} (hu : U.card = b)
    (hgood : b ≤ (F ∩ A).card + e) (hFA : ((F ∩ A) \ U).card ≤ 2*e) :
    (U \ (F ∩ A)).card ≤ 3*e := by
  have h₁ := card_sdiff_add_card_inter (F ∩ A) U
  have h₂ := card_sdiff_add_card_inter U (F ∩ A)
  rw [inter_comm U (F ∩ A)] at h₂
  omega

theorem start_avoid {n b e : ℕ} {H : Finset (Finset (Fin n))} {V : Finset (Fin n)}
    (hn : ¬ cover H ((b-e : ℕ) : ℝ)) (hv : V.card = b) :
    ∃ F ∈ H, (F ∩ V).card ≤ e := by
  have hle : b-e ≤ V.card := by omega
  obtain ⟨D,hD,hc⟩ := exists_subset_card_eq hle
  by_contra he
  apply hn
  refine ⟨D, by rw [hc], ?_⟩
  intro F hF
  by_contra hd
  have hsub : F ∩ V ⊆ V \ D := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    exact mem_sdiff.mpr ⟨h₂, fun hiD => hd ⟨i,hiD,h₁⟩⟩
  refine he ⟨F,hF,(card_le_card hsub).trans ?_⟩
  rw [card_sdiff_of_subset hD, hv, hc]
  omega

theorem start_large {n r b e : ℕ} {H : Finset (Finset (Fin n))} {X : Finset (Fin n)}
    (hr : Uniform H r) (hg : Good H b e) (hlive : Live H r e X) :
    ∀ T ∈ H, b ≤ (T ∩ X).card + 2*e := by
  intro T hT
  obtain ⟨A,hA,hsmall⟩ := hlive T (by rw [hr T hT]; omega)
  have hsub : T ∩ A ⊆ (T ∩ X) ∪ ((A ∩ T) \ X) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    by_cases hiX : i ∈ X
    · exact mem_union_left _ (mem_inter.mpr ⟨h₁,hiX⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h₂,h₁⟩,hiX⟩)
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  have hgood := hg T hT A hA
  omega

theorem start_cut {n e : ℕ} {X U V F A S : Finset (Fin n)}
    (hx : X = U ∪ V) (hFS : F ⊆ S) (hFV : (F ∩ V).card ≤ e)
    (hsmall : ((A ∩ S) \ X).card ≤ e) :
    ((F ∩ A) \ U).card ≤ 2*e := by
  have hsub : (F ∩ A) \ U ⊆ ((A ∩ S) \ X) ∪ (F ∩ V) := by
    intro i hi
    obtain ⟨hi',hiU⟩ := mem_sdiff.mp hi
    obtain ⟨hiF,hiA⟩ := mem_inter.mp hi'
    by_cases hiX : i ∈ X
    · rw [hx] at hiX
      exact mem_union_right _ (mem_inter.mpr ⟨hiF,(mem_union.mp hiX).resolve_left hiU⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hiA,hFS hiF⟩,hiX⟩)
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  omega

theorem start_edges {n r b e : ℕ} {H : Finset (Finset (Fin n))} {X U V : Finset (Fin n)}
    (hr : Uniform H r) (hg : Good H b e) (hn : ¬ cover H ((b-e : ℕ) : ℝ))
    (hlive : Live H r e X) (hx : X = U ∪ V) (hu : U.card = b) (hv : V.card = b) :
    (∀ T ∈ H, b ≤ (T ∩ X).card + 2*e) ∧
    ∃ F ∈ H, ∃ G ∈ H, ∃ A ∈ H,
      (F ∩ V).card ≤ e ∧ (G ∩ U).card ≤ e ∧
      ((F ∩ A) \ U).card ≤ 2*e ∧ ((G ∩ A) \ V).card ≤ 2*e ∧
      ((F ∩ G) ∩ A).card ≤ 3*e := by
  obtain ⟨F,hF,hFV⟩ := start_avoid hn hv
  obtain ⟨G,hG,hGU⟩ := start_avoid hn hu
  have hsize : (F ∪ G).card ≤ 2*r := by
    apply (card_union_le _ _).trans
    rw [hr F hF, hr G hG, two_mul]
  obtain ⟨A,hA,hsmall⟩ := hlive _ hsize
  have hFA := start_cut hx subset_union_left hFV hsmall
  have hGA := start_cut (hx.trans (union_comm U V)) subset_union_right hGU hsmall
  refine ⟨start_large hr hg hlive,F,hF,G,hG,A,hA,hFV,hGU,hFA,hGA,?_⟩
  have hsub : (F ∩ G) ∩ A ⊆ ((F ∩ A) \ U) ∪ (G ∩ U) := by
    intro i hi
    obtain ⟨hi',hiA⟩ := mem_inter.mp hi
    obtain ⟨hiF,hiG⟩ := mem_inter.mp hi'
    by_cases hiU : i ∈ U
    · exact mem_union_right _ (mem_inter.mpr ⟨hiG,hiU⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hiF,hiA⟩,hiU⟩)
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  omega

end PM616

namespace PM616
open Finset

/-- Four edges with empty common intersection must cover at least 3r-2 points. -/
theorem local1_four {n r : ℕ} {H : Finset (Finset (Fin n))}
    (hr : ∀ F ∈ H, F.card = r) (hl : local1 H r) {F G A K : Finset (Fin n)}
    (hF : F ∈ H) (hG : G ∈ H) (hA : A ∈ H) (hK : K ∈ H)
    (hD : Disjoint K ((F ∩ G) ∩ A)) :
    (F ∩ A).card + (G ∩ A).card + ((F ∩ G) \ A).card + (K ∩ (F ∪ G ∪ A)).card ≤ r + 2 := by
  have hsize : ¬ (K ∪ (F ∪ G ∪ A)).card ≤ 3*r-3 := by
    intro hs
    obtain ⟨T, hT, hc⟩ := hl _ hs
    obtain ⟨x, hxT, hxK⟩ := hc K (mem_filter.mpr ⟨hK, subset_union_left⟩)
    have hmem (U : Finset (Fin n)) (hu : U ∈ H) (hu' : U ⊆ F ∪ G ∪ A) : x ∈ U := by
      obtain ⟨y, hyT, hyU⟩ := hc U (mem_filter.mpr ⟨hu, hu'.trans subset_union_right⟩)
      rwa [card_le_one.mp hT x hxT y hyT]
    exact disjoint_left.mp hD hxK (mem_inter.mpr ⟨mem_inter.mpr
      ⟨hmem F hF (subset_union_left.trans subset_union_left),
       hmem G hG (subset_union_right.trans subset_union_left)⟩,
       hmem A hA subset_union_right⟩)
  have h₁ := card_union_add_card_inter F G
  have h₂ := card_union_add_card_inter (F ∪ G) A
  have h₃ := card_union_add_card_inter K (F ∪ G ∪ A)
  have h₄ := card_union_add_card_inter (F ∩ A) (G ∩ A)
  rw [show (F ∩ A) ∪ (G ∩ A) = (F ∪ G) ∩ A by ext; simp only [mem_inter, mem_union]; tauto,
      show (F ∩ A) ∩ (G ∩ A) = (F ∩ G) ∩ A by ext; simp only [mem_inter]; tauto] at h₄
  have h₅ := card_sdiff_add_card_inter (F ∩ G) A
  have := hr F hF
  have := hr G hG
  have := hr A hA
  have := hr K hK
  omega

end PM616

namespace PM616
open Finset

private theorem mid_card_aux {n : ℕ} {T U V : Finset (Fin n)}
    (ht : T ⊆ U ∪ V) : T.card ≤ U.card + V.card :=
  (card_le_card ht).trans (card_union_le _ _)

private theorem mid_missing {n b e : ℕ} {U Y : Finset (Fin n)}
    (hu : U.card = b) (hy : b ≤ Y.card + e) (hYU : (Y \ U).card ≤ 2*e) :
    (U \ Y).card ≤ 3*e ∧ Y.card ≤ b+2*e := by
  have h₁ := card_sdiff_add_card_inter Y U
  have h₂ := card_sdiff_add_card_inter U Y
  rw [inter_comm U Y] at h₂
  omega

private theorem mid_one {n r b e m h : ℕ} {H : Finset (Finset (Fin n))}
    (hr : Uniform H r) (hl : local1 H r) (hc : compress H r)
    (hg : Good H b e) (hn : ¬ cover H ((b-e : ℕ) : ℝ))
    (hrb : r ≤ 5*b+4) (he : 1 ≤ e) (heb : e ≤ b)
    (hm : 0 < m) (hmu : m*(2*(3*e)) ≤ b-e)
    (hmh : 6*r + m^2*(r-5*(b-e)+4*(3*e)+3) ≤ m*h)
    {X U V F G A : Finset (Fin n)}
    (hx : X = U ∪ V) (hu : U.card = b) (hv : V.card = b)
    (hxl : ∀ T ∈ H, b ≤ (T ∩ X).card + 2*e)
    (hF : F ∈ H) (hG : G ∈ H) (hA : A ∈ H)
    (hFA : ((F ∩ A) \ U).card ≤ 2*e) (hGA : ((G ∩ A) \ V).card ≤ 2*e)
    (hD : ((F ∩ G) ∩ A).card ≤ 3*e)
    (S : Finset (Fin n)) (hs : S.card ≤ 6*r) :
    ((F ∩ G) \ A).card ≤ b+16*e ∧
    ∃ K ∈ H, ((K ∩ S) \ (G ∪ A)).card ≤ h ∧
      (K ∩ G).card ≤ b+19*e ∧ ((K ∩ A) \ U).card ≤ 33*e ∧ (K ∩ V).card ≤ 9*e := by
  have hFA' := hg F hF A hA
  have hGA' := hg G hG A hA
  obtain ⟨hum, _⟩ := mid_missing hu hFA' hFA
  obtain ⟨hvm, hga⟩ := mid_missing hv hGA' hGA
  have hlo : ∀ E ∈ H, ∀ B ∈ H, b-e ≤ (E ∩ B).card := by
    intro E hE B hB
    exact Nat.sub_le_iff_le_add.mpr (hg E hE B hB)
  obtain ⟨K, hK, hkd, hkga, hspill⟩ :=
    hc G hG A hA S ((F ∩ G) ∩ A) (b-e) (b-e) (3*e) m hm hD
      (by omega) (hmu.trans (hlo G hG A hA)) hlo hn
  have hks : ((K ∩ S) \ (G ∪ A)).card ≤ h :=
    Nat.le_of_mul_le_mul_left (hspill.trans ((Nat.add_le_add_right hs _).trans hmh)) hm
  have hkv : (K ∩ V).card ≤ 9*e := by
    have hi : K ∩ V ⊆ (K ∩ (G ∩ A)) ∪ (V \ (G ∩ A)) := by
      intro x
      simp only [mem_inter, mem_union, mem_sdiff]
      tauto
    have := mid_card_aux hi
    omega
  have hkan : b ≤ ((K ∩ A) ∩ U).card + 14*e := by
    have hkuv : K ∩ X ⊆ (K ∩ U) ∪ (K ∩ V) := by
      rw [hx]
      intro x
      simp only [mem_inter, mem_union]
      tauto
    have hkuu : K ∩ U ⊆ ((K ∩ A) ∩ U) ∪ (U \ (F ∩ A)) := by
      intro x
      simp only [mem_inter, mem_union, mem_sdiff]
      tauto
    have := mid_card_aux hkuv
    have := mid_card_aux hkuu
    have := hxl K hK
    omega
  have hjoin : (K ∩ G).card + (K ∩ A).card ≤ (K ∩ (F ∪ G ∪ A)).card + 6*e := by
    have hi : (K ∩ G) ∪ (K ∩ A) ⊆ K ∩ (F ∪ G ∪ A) := by
      intro x
      simp only [mem_inter, mem_union]
      tauto
    have hh := card_union_add_card_inter (K ∩ G) (K ∩ A)
    rw [show (K ∩ G) ∩ (K ∩ A) = K ∩ (G ∩ A) by
      ext x
      simp only [mem_inter]
      tauto] at hh
    have := card_le_card hi
    omega
  have hfg : b ≤ ((F ∩ G) \ A).card + 4*e := by
    have := card_sdiff_add_card_inter (F ∩ G) A
    have := hg F hF G hG
    omega
  have hf := local1_four hr hl hF hG hA hK hkd
  have hkg := hg K hK G hG
  have hka := hg K hK A hA
  have hsd := card_sdiff_add_card_inter (K ∩ A) U
  exact ⟨by omega, K, hK, hks, by omega, by omega, hkv⟩

private theorem mid_split {n : ℕ} {X U V F G A K J : Finset (Fin n)}
    (hx : X = U ∪ V) :
    ((K ∩ J) \ ((F ∩ G) \ (A ∪ X))) ⊆
      (((J ∩ K) \ (F ∪ A)) ∪ ((K ∩ F) \ (G ∪ A))) ∪
      ((((K ∩ A) \ U) ∪ (J ∩ U)) ∪ ((F ∩ V) ∪ (G ∩ U))) := by
  rw [hx]
  intro i
  simp only [mem_sdiff, mem_inter, mem_union]
  rintro ⟨⟨ik, ij⟩, ih⟩
  by_cases ia : i ∈ A
  · right
    left
    by_cases iu : i ∈ U
    · exact Or.inr ⟨ij, iu⟩
    · exact Or.inl ⟨⟨ik, ia⟩, iu⟩
  by_cases hf : i ∈ F
  · by_cases ig : i ∈ G
    · right
      right
      have huv : i ∈ U ∨ i ∈ V := by
        by_contra h
        exact ih ⟨⟨hf, ig⟩, not_or.mpr ⟨ia, h⟩⟩
      exact huv.elim (fun iu => Or.inr ⟨ig, iu⟩) (fun iv => Or.inl ⟨hf, iv⟩)
    · exact Or.inl (Or.inr ⟨⟨ik, hf⟩, not_or.mpr ⟨ig, ia⟩⟩)
  · exact Or.inl (Or.inl ⟨⟨ij, ik⟩, not_or.mpr ⟨hf, ia⟩⟩)

private theorem mid_restrict {n h : ℕ} {S T U K : Finset (Fin n)}
    (hks : ((K ∩ (S ∪ T)) \ U).card ≤ h) :
    ((K ∩ S) \ U).card ≤ h ∧ ((K ∩ T) \ U).card ≤ h := by
  constructor
  · apply le_trans _ hks
    apply card_le_card
    intro x
    simp only [mem_sdiff, mem_inter, mem_union]
    tauto
  · apply le_trans _ hks
    apply card_le_card
    intro x
    simp only [mem_sdiff, mem_inter, mem_union]
    tauto

theorem mid_compress {n r b e m h : ℕ} {H : Finset (Finset (Fin n))}
    (hr : Uniform H r) (hl : local1 H r) (hc : compress H r)
    (hg : Good H b e) (hn : ¬ cover H ((b-e : ℕ) : ℝ))
    (hrb : r ≤ 5*b+4) (he : 1 ≤ e) (heb : e ≤ b)
    (hm : 0 < m) (hmu : m*(2*(3*e)) ≤ b-e)
    (hmh : 6*r + m^2*(r-5*(b-e)+4*(3*e)+3) ≤ m*h)
    {X U V F G A : Finset (Fin n)}
    (hx : X = U ∪ V) (_hd : Disjoint U V) (hu : U.card = b) (hv : V.card = b)
    (_hxr : X.card ≤ r) (hxl : ∀ T ∈ H, b ≤ (T ∩ X).card + 2*e)
    (hF : F ∈ H) (hG : G ∈ H) (hA : A ∈ H)
    (hFV : (F ∩ V).card ≤ e) (hGU : (G ∩ U).card ≤ e)
    (hFA : ((F ∩ A) \ U).card ≤ 2*e) (hGA : ((G ∩ A) \ V).card ≤ 2*e)
    (hD : ((F ∩ G) ∩ A).card ≤ 3*e)
    (S : Finset (Fin n)) (hs : S.card ≤ 2*r) :
    let W₀ := (F ∩ G) \ (A ∪ X)
    W₀.card ≤ b+16*e ∧
    ∃ K ∈ H, ∃ J ∈ H,
      ((K ∩ S) \ (G ∪ A)).card ≤ h ∧ ((J ∩ S) \ (F ∪ A)).card ≤ h ∧
      (K ∩ G).card ≤ b+19*e ∧ (J ∩ F).card ≤ b+19*e ∧
      ((K ∩ A) \ U).card ≤ 33*e ∧ ((J ∩ A) \ V).card ≤ 33*e ∧
      ((K ∩ J) \ W₀).card ≤ 2*h+44*e := by
  have hsize (T : Finset (Fin n)) (ht : T ∈ H) : (S ∪ T).card ≤ 6*r := by
    apply (card_union_le _ _).trans
    rw [hr T ht]
    omega
  obtain ⟨hw, K, hK, hks, hkg, hkau, _⟩ :=
    mid_one hr hl hc hg hn hrb he heb hm hmu hmh hx hu hv hxl hF hG hA hFA hGA hD
      (S ∪ F) (hsize F hF)
  obtain ⟨_, J, hJ, hjs, hjf, hjav, hju⟩ :=
    mid_one hr hl hc hg hn hrb he heb hm hmu hmh (hx.trans (union_comm U V))
      hv hu hxl hG hF hA hGA hFA (by rw [inter_comm G F]; exact hD)
      (S ∪ K) (hsize K hK)
  obtain ⟨hks', hkf⟩ := mid_restrict hks
  obtain ⟨hjs', hjk⟩ := mid_restrict hjs
  refine ⟨?_, K, hK, J, hJ, hks', hjs', hkg, hjf, hkau, hjav, ?_⟩
  · apply le_trans _ hw
    apply card_le_card
    intro x
    simp only [mem_sdiff, mem_union]
    tauto
  · have ht := mid_card_aux (mid_split (F := F) (G := G) (A := A) (K := K) (J := J) hx)
    have h₁ := card_union_le ((J ∩ K) \ (F ∪ A)) ((K ∩ F) \ (G ∪ A))
    have h₂ := card_union_le (((K ∩ A) \ U) ∪ (J ∩ U)) ((F ∩ V) ∪ (G ∩ U))
    have h₃ := card_union_le ((K ∩ A) \ U) (J ∩ U)
    have h₄ := card_union_le (F ∩ V) (G ∩ U)
    omega

end PM616

namespace PM616
open Finset

/-- Retain up to b points of W₀, padding only inside the complement of X. -/
theorem trim_pad {n r b e : ℕ} {X W₀ : Finset (Fin n)}
    (hn : r ≤ n) (hrb : 3*b ≤ r) (hx : X.card = 2*b)
    (hsize : W₀.card ≤ b+16*e) (hd : Disjoint W₀ X) :
    ∃ W : Finset (Fin n), W.card = b ∧ Disjoint W X ∧ (W₀ \ W).card ≤ 16*e := by
  have hspace : b ≤ Xᶜ.card := by
    rw [card_compl, Fintype.card_fin, hx]
    omega
  obtain ⟨Y, _, hy, hcard⟩ := exists_subsuperset_card_eq (empty_subset W₀)
    (show (∅ : Finset (Fin n)).card ≤ min b W₀.card by simp) (min_le_right _ _)
  obtain ⟨W, hyw, hw, hwc⟩ := exists_subsuperset_card_eq
    (hy.trans (subset_compl_iff_disjoint_right.mpr hd)) (hcard.le.trans (min_le_left _ _)) hspace
  refine ⟨W, hwc, subset_compl_iff_disjoint_right.mp hw, ?_⟩
  have hkeep := card_le_card (subset_inter hy hyw)
  have hsplit := card_sdiff_add_card_inter W₀ W
  omega

/-- The common part of K and J left in W₀ accounts for most of K ∩ G.
The same argument will be used with the two witnesses interchanged. -/
theorem end_estimate {n b e h : ℕ} {K J G A U W₀ W S : Finset (Fin n)}
    (hwg : W₀ ⊆ G) (htrim : (W₀ \ W).card ≤ 16*e)
    (hkj : b ≤ (K ∩ J).card + e) (hout : ((K ∩ J) \ W₀).card ≤ 2*h+44*e)
    (hs : ((K ∩ S) \ (G ∪ A)).card ≤ h) (hg : (K ∩ G).card ≤ b+19*e)
    (ha : ((K ∩ A) \ U).card ≤ 33*e) :
    ((K ∩ S) \ (U ∪ W)).card ≤ 3*h+113*e := by
  have hin : (K ∩ J) ∩ W₀ ⊆ (K ∩ G) ∩ W₀ := by
    intro x hx
    obtain ⟨hkj', h₀⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hkj').1, hwg h₀⟩, h₀⟩
  have hg' : ((K ∩ G) \ W₀).card ≤ 2*h+64*e := by
    have hkeep := card_le_card hin
    have h₁ := card_sdiff_add_card_inter (K ∩ J) W₀
    have h₂ := card_sdiff_add_card_inter (K ∩ G) W₀
    omega
  have hcover : (K ∩ S) \ (U ∪ W) ⊆
      (((K ∩ S) \ (G ∪ A)) ∪ ((K ∩ A) \ U)) ∪ (((K ∩ G) \ W₀) ∪ (W₀ \ W)) := by
    intro x
    simp only [mem_inter, mem_union, mem_sdiff]
    tauto
  refine (card_le_card hcover).trans ((card_union_le _ _).trans ?_)
  refine (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)).trans ?_
  omega

/-- Fix W from the middle construction before choosing the test set S. -/
theorem end_live {n r b e h : ℕ} {H : Finset (Finset (Fin n))}
    {X U V F G A : Finset (Fin n)}
    (hn : r ≤ n) (hrb : 3*b ≤ r) (hx : X.card = 2*b) (hg : Good H b e)
    (hmid : ∀ S : Finset (Fin n), S.card ≤ 2*r →
      let W₀ := (F ∩ G) \ (A ∪ X)
      W₀.card ≤ b+16*e ∧
      ∃ K ∈ H, ∃ J ∈ H,
        ((K ∩ S) \ (G ∪ A)).card ≤ h ∧ ((J ∩ S) \ (F ∪ A)).card ≤ h ∧
        (K ∩ G).card ≤ b+19*e ∧ (J ∩ F).card ≤ b+19*e ∧
        ((K ∩ A) \ U).card ≤ 33*e ∧ ((J ∩ A) \ V).card ≤ 33*e ∧
        ((K ∩ J) \ W₀).card ≤ 2*h+44*e) :
    ∃ W : Finset (Fin n), W.card = b ∧ Disjoint W X ∧
      Live H r (3*h+113*e) (U ∪ W) ∧ Live H r (3*h+113*e) (V ∪ W) := by
  let W₀ := (F ∩ G) \ (A ∪ X)
  have hd : Disjoint W₀ X := disjoint_left.mpr fun _ hw hx' =>
    (mem_sdiff.mp hw).2 (mem_union_right _ hx')
  have hsize : W₀.card ≤ b+16*e := (hmid ∅ (by simp)).1
  obtain ⟨W, hW, hdW, ht⟩ := trim_pad hn hrb hx hsize hd
  refine ⟨W, hW, hdW, ?_, ?_⟩
  · intro S hs
    obtain ⟨K, hK, J, hJ, sk, _, kg, _, ka, _, kj⟩ := (hmid S hs).2
    exact ⟨K, hK, end_estimate (sdiff_subset.trans inter_subset_right) ht
      (hg K hK J hJ) kj sk kg ka⟩
  · intro S hs
    obtain ⟨K, hK, J, hJ, _, sj, _, jf, _, ja, kj⟩ := (hmid S hs).2
    rw [inter_comm K J] at kj
    exact ⟨J, hJ, end_estimate (sdiff_subset.trans inter_subset_left) ht
      (hg J hJ K hK) kj sj jf ja⟩

end PM616

namespace PM616
open Finset

theorem system_edge_live {n r b e δ : ℕ} {H : Finset (Finset (Fin n))}
    {X T : Finset (Fin n)} (hr : Uniform H r) (hg : Good H b e)
    (hx : Live H r δ X) (hT : T ∈ H) :
    b ≤ (T ∩ X).card + e + δ := by
  obtain ⟨A,hA,hsmall⟩ := hx T (by rw [hr T hT]; omega)
  have hsub : T ∩ A ⊆ (T ∩ X) ∪ ((A ∩ T) \ X) := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    by_cases hiX : i ∈ X
    · exact mem_union_left _ (mem_inter.mpr ⟨h₁,hiX⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h₂,h₁⟩,hiX⟩)
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  have hgood := hg T hT A hA
  omega

theorem system_live_pair {n r b e δ : ℕ} {H : Finset (Finset (Fin n))}
    {X Y : Finset (Fin n)} (hr : Uniform H r) (hg : Good H b e)
    (hx : Live H r δ X) (hy : Live H r δ Y) (hs : X.card ≤ 2*r) :
    b ≤ (X ∩ Y).card + e + 2*δ := by
  obtain ⟨K,hK,hsmall⟩ := hy X hs
  have hsub : K ∩ X ⊆ (X ∩ Y) ∪ ((K ∩ X) \ Y) := by
    intro i hi
    by_cases hiY : i ∈ Y
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hi).2,hiY⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hiY⟩)
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  have hgood := system_edge_live hr hg hx hK
  omega

theorem system_from_extension {n r L M δ : ℕ} {H : Finset (Finset (Fin n))}
    (hr : Uniform H r) (hs : sparse H r) (hc : core H r L)
    (hδ : r/L ≤ δ) (hM : r/L + 2*δ ≤ r/M)
    (ext : ∀ X : Finset (Fin n), X.card = 2*(r/5) → Live H r (r/L) X →
      ∀ U ⊆ X, U.card = r/5 → ∃ W : Finset (Fin n),
      W.card = r/5 ∧ Disjoint W X ∧ Live H r δ (U ∪ W) ∧ Live H r δ ((X \ U) ∪ W)) :
    system (n := n) r M := by
  classical
  obtain ⟨hg,_,P,Q,R,hP,hQ,hR,hPQ,hPR,hQR,h₁,h₂,h₃⟩ := hc
  have hcard : (P ∪ Q ∪ R).card ≤ 3*r/5 := by
    have hpq := card_union_le P Q
    have hpqr := card_union_le (P ∪ Q) R
    omega
  obtain ⟨Y,hY,_,hy⟩ := hs _ hcard ∅ (empty_subset _) (by simp)
  let V := (univ : Finset (Finset (Fin n))).filter
    (fun X => X.card = 2*(r/5) ∧ Live H r δ X)
  have memV (X : Finset (Fin n)) : X ∈ V ↔ X.card = 2*(r/5) ∧ Live H r δ X := by
    simp only [V,mem_filter,mem_univ,true_and]
  refine ⟨P,Q,R,Y,V,hP,hQ,hR,hPQ,hPR,hQR,hy,?_,?_,?_⟩
  · intro F hF
    have h := system_edge_live hr hg ((memV F).mp hF).2 hY
    rw [inter_comm Y F] at h
    omega
  · intro F hF G hG
    obtain ⟨hf,hfx⟩ := (memV F).mp hF
    have h := system_live_pair hr hg hfx ((memV G).mp hG).2 (by omega)
    omega
  · intro X hX
    have base : X.card = 2*(r/5) ∧ Live H r (r/L) X := by
      simp only [mem_insert,mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · refine ⟨by rw [card_union_of_disjoint hPQ,hP,hQ,two_mul], ?_⟩
        exact fun S hS => h₁ S (by omega)
      · refine ⟨by rw [card_union_of_disjoint hPR,hP,hR,two_mul], ?_⟩
        exact fun S hS => h₂ S (by omega)
      · refine ⟨by rw [card_union_of_disjoint hQR,hQ,hR,two_mul], ?_⟩
        exact fun S hS => h₃ S (by omega)
    obtain ⟨hcX,hlX⟩ := base
    refine ⟨(memV X).mpr ⟨hcX,?_⟩,?_⟩
    · intro S hS
      obtain ⟨A,hA,ha⟩ := hlX S hS
      exact ⟨A,hA,ha.trans hδ⟩
    · intro U hUX hU
      obtain ⟨W,hW,hWX,hl,hr'⟩ := ext X hcX hlX U hUX hU
      refine ⟨W,hW,hWX,(memV _).mpr ⟨?_,hl⟩,(memV _).mpr ⟨?_,hr'⟩⟩
      · rw [card_union_of_disjoint (hWX.symm.mono_left hUX),hU,hW,two_mul]
      · rw [card_union_of_disjoint (hWX.symm.mono_left sdiff_subset),
          card_sdiff_of_subset hUX,hW,hcX,hU]
        omega

end PM616

namespace PM616

/-- A single choice of the compression depth works for every sufficiently large rank.
The factor 100 absorbs both the remainder modulo 5 and the two error terms. -/
theorem params {M m r : ℕ} (hM : 0 < M) (heq : m = 1000*M) (hr : 100*m^2 ≤ r) :
    let b := r/5
    let e := r/(100*m^2)
    let h := 16*(r/m)
    1 ≤ e ∧ e ≤ b ∧ 0 < m ∧ m*(2*(3*e)) ≤ b-e ∧
    6*r + m^2*(r-5*(b-e)+4*(3*e)+3) ≤ m*h ∧
    e + 2*(3*h+113*e) ≤ r/M := by
  intro b e h
  have hm : 1 ≤ m := by omega
  have hm2 : m ≤ m^2 := by rw [sq]; simpa using Nat.mul_le_mul_left m hm
  have hL : 0 < 100*m^2 := by positivity
  have he : 1 ≤ e := (Nat.le_div_iff_mul_le hL).mpr (by simpa using hr)
  have he' : 100*(m^2*e) ≤ r := by
    rw [← Nat.mul_assoc, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have he1 : e ≤ m*e := by simpa using Nat.mul_le_mul_right e hm
  have he2 : m*e ≤ m^2*e := Nat.mul_le_mul_right _ hm2
  have hb : e ≤ b := by unfold b; omega
  refine ⟨he,hb,hm,?_,?_,?_⟩
  · rw [show m*(2*(3*e)) = 6*(m*e) by ring]
    unfold b
    omega
  · have ht : r-5*(b-e)+4*(3*e)+3 ≤ 24*e := by unfold b at *; omega
    have hv := Nat.mul_le_mul_left (m^2) ht
    rw [show m^2*(24*e) = 24*(m^2*e) by ring] at hv
    have hw : m*(r/m) + r % m = r := Nat.div_add_mod r m
    have hrem := Nat.mod_lt r hm
    unfold h
    rw [show m*(16*(r/m)) = 16*(m*(r/m)) by ring]
    omega
  · have hd : e ≤ r/m := (Nat.le_div_iff_mul_le hm).mpr (by rw [Nat.mul_comm]; omega)
    apply (Nat.le_div_iff_mul_le hM).mpr
    have hx : e + 2*(3*h+113*e) ≤ (r/m)*1000 := by unfold h; omega
    refine (Nat.mul_le_mul_right M hx).trans ?_
    rw [Nat.mul_assoc, ← heq]
    exact Nat.div_mul_le_self _ _

end PM616

namespace PM616

theorem extend_all {n r L M m : ℕ} {H : Finset (Finset (Fin n))}
    (hM : 0 < M) (hm0 : m = 1000*M) (hL : L = 100*m^2) (hlarge : L ≤ r)
    (hr : Uniform H r) (hl : local1 H r) (hs : sparse H r)
    (hc : compress H r) (hbase : core H r L) : system (n := n) r M := by
  subst L
  let b := r/5
  let e := r/(100*m^2)
  let h := 16*(r/m)
  obtain ⟨he,heb,hm,hmu,hmh,hδ⟩ := params hM hm0 hlarge
  have hg : Good H b e := hbase.1
  have hn : ¬ cover H ((b-e : ℕ) : ℝ) := hbase.2.1
  refine system_from_extension hr hs hbase (δ := 3*h+113*e) ?_ hδ ?_
  · change e ≤ 3*h+113*e
    omega
  intro X hX hlive U hUX hu
  let V := X \ U
  have hu' : U.card = b := hu
  have hX' : X.card = 2*b := hX
  have hx : X = U ∪ V := (Finset.union_sdiff_of_subset hUX).symm
  have hv : V.card = b := by
    unfold V
    rw [Finset.card_sdiff_of_subset hUX,hX',hu']
    omega
  have hd : Disjoint U V := Finset.disjoint_sdiff
  have hb : r ≤ 5*b+4 := by unfold b; omega
  have hxr : X.card ≤ r := by unfold b at hX'; omega
  obtain ⟨hxl,F,hF,G,hG,A,hA,hFV,hGU,hFA,hGA,hD⟩ := start_edges hr hg hn hlive hx hu' hv
  have hnr : r ≤ n := by
    simpa only [hr F hF,Fintype.card_fin] using Finset.card_le_univ F
  have hb' : 3*b ≤ r := by unfold b; omega
  exact end_live hnr hb' hX' hg (mid_compress hr hl hc hg hn hb he heb hm hmu hmh
    hx hd hu' hv hxr hxl hF hG hA hFV hGU hFA hGA hD)

end PM616

theorem pm616Extension :
    (letI := Classical.propDecidable;
    let cover {n : ℕ} (H : Finset (Finset (Fin n))) (x : ℝ) : Prop :=
      ∃ T : Finset (Fin n), (T.card : ℝ) ≤ x ∧ ∀ F ∈ H, ∃ v ∈ T, v ∈ F;
    let local1 {n : ℕ} (H : Finset (Finset (Fin n))) (r : ℕ) : Prop :=
      ∀ S : Finset (Fin n), S.card ≤ 3*r-3 → ∃ T : Finset (Fin n), T.card ≤ 1 ∧
        ∀ F ∈ H.filter (fun F => F ⊆ S), ∃ v ∈ T, v ∈ F;
    let sparse {n : ℕ} (H : Finset (Finset (Fin n))) (r : ℕ) : Prop :=
      ∀ S : Finset (Fin n), S.card ≤ 3*r/5 → ∀ D ⊆ S, D.card ≤ r/56 →
        ∃ F ∈ H, Disjoint F D ∧ 250*(F ∩ S).card ≤ 99*r;
    let compress {n : ℕ} (H : Finset (Finset (Fin n))) (r : ℕ) : Prop :=
      ∀ (A : Finset (Fin n)), A ∈ H → ∀ B ∈ H, ∀ (S D : Finset (Fin n)) (t b u m : ℕ),
      0 < m → D.card ≤ u → (A ∩ B).card ≤ t+u → m*(2*u) ≤ (A ∩ B).card →
      (∀ E ∈ H, ∀ G ∈ H, b ≤ (E ∩ G).card) → ¬ cover H (t:ℝ) →
      ∃ F ∈ H, Disjoint F D ∧ (F ∩ (A ∩ B)).card ≤ 2*u ∧
        m * ((F ∩ S) \ (A ∪ B)).card ≤ S.card+m^2*(r-5*b+4*u+3);
    let core {n : ℕ} (H : Finset (Finset (Fin n))) (r L : ℕ) : Prop :=
      let b := r/5
      let e := r/L
      let live := fun (X : Finset (Fin n)) => ∀ S : Finset (Fin n), S.card ≤ 10*r →
        ∃ F ∈ H, ((F ∩ S) \ X).card ≤ e
      (∀ F ∈ H, ∀ G ∈ H, b ≤ (F ∩ G).card + e) ∧
      (¬ cover H ((b-e : ℕ) : ℝ)) ∧
      ∃ P Q R : Finset (Fin n), P.card = b ∧ Q.card = b ∧ R.card = b ∧
        Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R ∧
        live (P ∪ Q) ∧ live (P ∪ R) ∧ live (Q ∪ R);
    let system {n : ℕ} (r M : ℕ) : Prop :=
      let b := r/5
      let e := r/M
      ∃ (P Q R Y : Finset (Fin n)) (V : Finset (Finset (Fin n))),
        P.card = b ∧ Q.card = b ∧ R.card = b ∧
        Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R ∧
        250*(Y ∩ (P ∪ Q ∪ R)).card ≤ 99*r ∧
        (∀ F ∈ V, b ≤ (F ∩ Y).card + e) ∧
        (∀ F ∈ V, ∀ G ∈ V, b ≤ (F ∩ G).card + e) ∧
        ∀ X ∈ ({P ∪ Q, P ∪ R, Q ∪ R} : Finset (Finset (Fin n))), X ∈ V ∧
          ∀ U ⊆ X, U.card = b → ∃ W : Finset (Fin n), W.card = b ∧ Disjoint W X ∧
            U ∪ W ∈ V ∧ (X \ U) ∪ W ∈ V;
    ∀ M : ℕ, 0 < M → ∃ L : ℕ, 0 < L ∧ ∃ R : ℕ, ∀ r ≥ R,
      ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
      (∀ F ∈ H, F.card = r) → local1 H r → sparse H r → compress H r →
      core H r L → system (n := n) r M) := by
  intro Cover Local Sparse Compress Core GoalFamily M hM
  let m := 1000*M
  let L := 100*m^2
  have hm : 0 < m := by unfold m; positivity
  refine ⟨L,by unfold L; positivity,L,?_⟩
  intro r hr n H hu hl hs hc hb
  have h₁ : Local H r = PM616.local1 H r := by
    unfold Local PM616.local1
    congr!
  have h₂ : Sparse H r = PM616.sparse H r := by
    unfold Sparse PM616.sparse
    congr!
  have h₃ : Compress H r = PM616.compress H r := by
    unfold Compress PM616.compress Cover PM616.cover
    congr!
  have h₄ : Core H r L = PM616.core H r L := by
    simp only [Core,PM616.core,Cover,PM616.cover]
    congr!
  have h₅ : GoalFamily (n := n) r M = PM616.system (n := n) r M := by
    simp only [GoalFamily,PM616.system]
    congr!
  rw [h₅]
  exact PM616.extend_all hM (m := m) rfl (L := L) rfl hr hu (h₁.mp hl) (h₂.mp hs)
    (h₃.mp hc) (h₄.mp hb)

theorem main_result : (letI := Classical.propDecidable;
let cover {n : ℕ} (H : Finset (Finset (Fin n))) (x : ℝ) : Prop :=
  ∃ T : Finset (Fin n), (T.card : ℝ) ≤ x ∧ ∀ F ∈ H, ∃ v ∈ T, v ∈ F;
let local1 {n : ℕ} (H : Finset (Finset (Fin n))) (r : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ 3*r-3 → ∃ T : Finset (Fin n), T.card ≤ 1 ∧
    ∀ F ∈ H.filter (fun F => F ⊆ S), ∃ v ∈ T, v ∈ F;
let sparse {n : ℕ} (H : Finset (Finset (Fin n))) (r : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ 3*r/5 → ∀ D ⊆ S, D.card ≤ r/56 →
    ∃ F ∈ H, Disjoint F D ∧ 250*(F ∩ S).card ≤ 99*r;
let compress {n : ℕ} (H : Finset (Finset (Fin n))) (r : ℕ) : Prop :=
  ∀ (A : Finset (Fin n)), A ∈ H → ∀ B ∈ H, ∀ (S D : Finset (Fin n)) (t b u m : ℕ),
  0 < m → D.card ≤ u → (A ∩ B).card ≤ t+u → m*(2*u) ≤ (A ∩ B).card →
  (∀ E ∈ H, ∀ G ∈ H, b ≤ (E ∩ G).card) → ¬ cover H (t:ℝ) →
  ∃ F ∈ H, Disjoint F D ∧ (F ∩ (A ∩ B)).card ≤ 2*u ∧
    m * ((F ∩ S) \ (A ∪ B)).card ≤ S.card+m^2*(r-5*b+4*u+3);
let core {n : ℕ} (H : Finset (Finset (Fin n))) (r L : ℕ) : Prop :=
  let b := r/5
  let e := r/L
  let live := fun (X : Finset (Fin n)) => ∀ S : Finset (Fin n), S.card ≤ 10*r →
    ∃ F ∈ H, ((F ∩ S) \ X).card ≤ e
  (∀ F ∈ H, ∀ G ∈ H, b ≤ (F ∩ G).card + e) ∧
  (¬ cover H ((b-e : ℕ) : ℝ)) ∧
  ∃ P Q R : Finset (Fin n), P.card = b ∧ Q.card = b ∧ R.card = b ∧
    Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R ∧
    live (P ∪ Q) ∧ live (P ∪ R) ∧ live (Q ∪ R);
let system {n : ℕ} (r M : ℕ) : Prop :=
  let b := r/5
  let e := r/M
  ∃ (P Q R Y : Finset (Fin n)) (V : Finset (Finset (Fin n))),
    P.card = b ∧ Q.card = b ∧ R.card = b ∧
    Disjoint P Q ∧ Disjoint P R ∧ Disjoint Q R ∧
    250*(Y ∩ (P ∪ Q ∪ R)).card ≤ 99*r ∧
    (∀ F ∈ V, b ≤ (F ∩ Y).card + e) ∧
    (∀ F ∈ V, ∀ G ∈ V, b ≤ (F ∩ G).card + e) ∧
    ∀ X ∈ ({P ∪ Q, P ∪ R, Q ∪ R} : Finset (Finset (Fin n))), X ∈ V ∧
      ∀ U ⊆ X, U.card = b → ∃ W : Finset (Fin n), W.card = b ∧ Disjoint W X ∧
        U ∪ W ∈ V ∧ (X \ U) ∪ W ∈ V;
∀ M : ℕ, 0 < M → ∃ L : ℕ, 0 < L ∧ ∃ R : ℕ, ∀ r ≥ R,
  ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
  (∀ F ∈ H, F.card = r) → local1 H r → sparse H r → compress H r →
  core H r L → system (n := n) r M) :=
by
  exact pm616Extension

#print axioms main_result
