open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure using (str)
open import Cubical.Foundations.HLevels using (isSetΠ2)
open import Cubical.Data.Sigma

open import DPRLR.Simplicial.Hom
open import DPRLR.Simplicial.Contravariant
open import DPRLR.Simplicial.Product using (Σ≤)
open import DPRLR.Simplicial.Function
open import DPRLR.Simplicial.PreorderLocalization using (⌞_⌟)
open import DPRLR.Object.Model.Model
open import DPRLR.Cubical.Path using (ΣPathP-subst)

module DPRLR.Gluing.LogicalRelations.Function
  {ℓS ℓM : Level} (𝓜 : SimpleCwF ℓS ℓM) where
  open import DPRLR.Gluing.LogicalRelations.Judgment 𝓜
  open import DPRLR.Gluing.LogicalRelations.Substitution 𝓜
  open import DPRLR.Gluing.Base 𝓜

  FUN∙ :
    (A B : GluTy)
    → ⌞ Tmₘ εₘ (A ° ⇒ₘ B °) ⌟
    → Type ℓM
  FUN∙ A B F =
    (M° : ⌞ Tmₘ εₘ (A °) ⌟)
    → ⌞ (A ∙) M° ⌟
    → ⌞ (B ∙) (appₘ F M°) ⌟

  FUN-contravariant :
    (A B : GluTy)
    → isContravariant (FUN∙ A B)
  FUN-contravariant A B =
    contravariant-Π λ M° →
      contravariant-Π λ _ →
        contravariant-reindex
          (λ F → appₘ F M°)
          (B .contravariant)

  FUN :
    (A B : GluTy)
    → GluTy
  FUN A B ° = A ° ⇒ₘ B °
  (FUN A B ∙) F = FUN∙ A B F ,
    isSetΠ2 λ M° _ → str ((B ∙) (appₘ F M°))
  (FUN A B) .contravariant = FUN-contravariant A B

  APP₀ : (A B : GluTy)
    → GluTm₀ (FUN A B) → GluTm₀ A → GluTm₀ B
  APP₀ A B (f , f∙) (m , m∙) = appₘ f m , f∙ m m∙

  APP : {Γ : GluCtx} {A B : GluTy}
    → GluTm Γ (FUN A B) → GluTm Γ A → GluTm Γ B
  APP F M ° = appₘ (F °) (M °)
  (APP {B = B} F M ∙) γ° γ∙ =
    subst (λ x → ⌞ (B ∙) x ⌟) (sym (app[]ₘ (F °) (M °) γ°))
      ((F ∙) γ° γ∙ ((M °) [ γ° ]Tmₘ) ((M ∙) γ° γ∙))

  APP[]₀ : {Γ : GluCtx} {A B : GluTy}
    (F : GluTm Γ (FUN A B)) (M : GluTm Γ A) (γ : GluSub₀ Γ)
    → (APP {A = A} {B = B} F M) [ γ ]Tm₀ ≡ APP₀ A B (F [ γ ]Tm₀) (M [ γ ]Tm₀)
  APP[]₀ {A = A} {B = B} F M (γ° , γ∙) = sym
    (ΣPathP-subst (λ x → ⌞ (B ∙) x ⌟) (sym (app[]ₘ (F °) (M °) γ°))
      ((F ∙) γ° γ∙ ((M °) [ γ° ]Tmₘ) ((M ∙) γ° γ∙)))

  APP[] : {Γ Δ : GluCtx} {A B : GluTy}
    (F : GluTm Δ (FUN A B)) (M : GluTm Δ A) (σ : GluSub Γ Δ)
    → (APP {A = A} {B = B} F M) [ σ ]Tmᵍ ≡ APP {A = A} {B = B} (F [ σ ]Tmᵍ) (M [ σ ]Tmᵍ)
  APP[] {A = A} {B = B} F M σ =
    GluTm-ext (app[]ₘ (F °) (M °) (σ °)) λ γ →
        ((APP {A = A} {B = B} F M) [ σ ]Tmᵍ) [ γ ]Tm₀
      ≡⟨ Tm-∘₀ (APP {A = A} {B = B} F M) σ γ ⟩
        (APP {A = A} {B = B} F M) [ σ ∘₀ γ ]Tm₀
      ≡⟨ APP[]₀ {A = A} {B = B} F M (σ ∘₀ γ) ⟩
        APP₀ A B (F [ σ ∘₀ γ ]Tm₀) (M [ σ ∘₀ γ ]Tm₀)
      ≡⟨ cong₂ (APP₀ A B) (sym (Tm-∘₀ F σ γ)) (sym (Tm-∘₀ M σ γ)) ⟩
        APP₀ A B ((F [ σ ]Tmᵍ) [ γ ]Tm₀) ((M [ σ ]Tmᵍ) [ γ ]Tm₀)
      ≡⟨ sym (APP[]₀ {A = A} {B = B} (F [ σ ]Tmᵍ) (M [ σ ]Tmᵍ) γ) ⟩
        (APP {A = A} {B = B} (F [ σ ]Tmᵍ) (M [ σ ]Tmᵍ)) [ γ ]Tm₀
      ∎

  LAM : {Γ : GluCtx} {A B : GluTy}
    → GluTm (Γ ▷ᵍ A) B → GluTm Γ (FUN A B)
  LAM N ° = lamₘ (N °)
  (LAM {Γ = Γ} {A = A} {B = B} N ∙) γ° γ∙ m m∙ =
    contravariant-transport (B .contravariant) (β⇒-substₘ (N °) γ° m)
      (snd (N [ ⟨_,_⟩₀ {Γ = Γ} {A = A} (γ° , γ∙) (m , m∙) ]Tm₀))

  LAM[] : {Γ Δ : GluCtx} {A B : GluTy}
    (N : GluTm (Δ ▷ᵍ A) B) (σ : GluSub Γ Δ)
    → (LAM {Γ = Δ} {A = A} {B = B} N) [ σ ]Tmᵍ
      ≡ LAM {Γ = Γ} {A = A} {B = B} (N [ liftᵍ {A = A} σ ]Tmᵍ)
  LAM[] {Γ = Γ} {Δ = Δ} {A = A} {B = B} N σ =
    GluTm-ext (lam[]ₘ (N °) (σ °)) λ γ →
        ((LAM {Γ = Δ} {A = A} {B = B} N) [ σ ]Tmᵍ) [ γ ]Tm₀
      ≡⟨ Tm-∘₀ (LAM {Γ = Δ} {A = A} {B = B} N) σ γ ⟩
        (LAM {Γ = Δ} {A = A} {B = B} N) [ σ ∘₀ γ ]Tm₀
      ≡⟨ naturality γ ⟩
        (LAM {Γ = Γ} {A = A} {B = B} Nσ) [ γ ]Tm₀
      ∎
    where
    Nσ : GluTm (Γ ▷ᵍ A) B
    Nσ = N [ liftᵍ {A = A} σ ]Tmᵍ

    body-path : (γ : GluSub₀ Γ) (m : GluTm₀ A)
      → Nσ [ ⟨_,_⟩₀ {Γ = Γ} {A = A} γ m ]Tm₀
        ≡ N [ ⟨_,_⟩₀ {Γ = Δ} {A = A} (σ ∘₀ γ) m ]Tm₀
    body-path γ m =
        Nσ [ ⟨_,_⟩₀ {Γ = Γ} {A = A} γ m ]Tm₀
      ≡⟨ Tm-∘₀ N (liftᵍ {A = A} σ) (⟨_,_⟩₀ {Γ = Γ} {A = A} γ m) ⟩
        N [ liftᵍ {A = A} σ ∘₀ ⟨_,_⟩₀ {Γ = Γ} {A = A} γ m ]Tm₀
      ≡⟨ cong (N [_]Tm₀) (lift-⟨⟩₀ {A = A} σ γ m) ⟩
        N [ ⟨_,_⟩₀ {Γ = Δ} {A = A} (σ ∘₀ γ) m ]Tm₀
      ∎

    naturality : (γ : GluSub₀ Γ)
      → (LAM {Γ = Δ} {A = A} {B = B} N) [ σ ∘₀ γ ]Tm₀ ≡ (LAM {Γ = Γ} {A = A} {B = B} Nσ) [ γ ]Tm₀
    naturality (γ° , γ∙) = ΣPathP (base , λ i m m∙ →
      contravariant-transport-cong (B .contravariant) (tm-thinₘ εₘ (B °))
        (cong (λ f → appₘ f m) base) (cong fst (sym (body-path (γ° , γ∙) (m , m∙))))
        (β⇒-substₘ (N °) ((σ °) ∘ₘ γ°) m)
        (β⇒-substₘ (Nσ °) γ° m)
        (λ j → snd (body-path (γ° , γ∙) (m , m∙) (~ j))) i)
      where
      base : lamₘ (N °) [ (σ °) ∘ₘ γ° ]Tmₘ
        ≡ lamₘ (Nσ °) [ γ° ]Tmₘ
      base =
          lamₘ (N °) [ (σ °) ∘ₘ γ° ]Tmₘ
        ≡⟨ sym (Tm-∘ₘ (lamₘ (N °)) (σ °) γ°) ⟩
          (lamₘ (N °) [ σ ° ]Tmₘ) [ γ° ]Tmₘ
        ≡⟨ cong (_[ γ° ]Tmₘ) (lam[]ₘ (N °) (σ °)) ⟩
          lamₘ (Nσ °) [ γ° ]Tmₘ
        ∎

  FUN-preserves-β : {Γ : GluCtx} {A B : GluTy}
    (N : GluTm (Γ ▷ᵍ A) B) (M : GluTm Γ A)
    → APP {A = A} {B = B} (LAM {Γ = Γ} {A = A} {B = B} N) M ≤ N [ ⟨ idᵍ Γ , M ⟩ᵍ ]Tmᵍ
  FUN-preserves-β {Γ} {A} {B} N M =
    GluTm-hom (β⇒ₘ (N °) (M °)) λ γ →
      subst2 _≤_ (sym (APP[]₀ {A = A} {B = B} (LAM {Γ = Γ} {A = A} {B = B} N) M γ)) (sym (contractum γ))
        (Σ≤ (β⇒-substₘ (N °) (fst γ) (fst (M [ γ ]Tm₀)))
          (contravariant-universal-from (B .contravariant) refl))
    where
    contractum : (γ : GluSub₀ Γ)
      → (N [ ⟨ idᵍ Γ , M ⟩ᵍ ]Tmᵍ) [ γ ]Tm₀
        ≡ N [ ⟨_,_⟩₀ {Γ = Γ} {A = A} γ (M [ γ ]Tm₀) ]Tm₀
    contractum γ =
        (N [ ⟨ idᵍ Γ , M ⟩ᵍ ]Tmᵍ) [ γ ]Tm₀
      ≡⟨ Tm-∘₀ N (⟨ idᵍ Γ , M ⟩ᵍ) γ ⟩
        N [ ⟨ idᵍ Γ , M ⟩ᵍ ∘₀ γ ]Tm₀
      ≡⟨ cong (N [_]Tm₀) (⟨id⟩-∘₀ M γ) ⟩
        N [ ⟨_,_⟩₀ {Γ = Γ} {A = A} γ (M [ γ ]Tm₀) ]Tm₀
      ∎

  FUNη-body : {Γ : GluCtx} {A B : GluTy}
    → GluTm Γ (FUN A B) → GluTm (Γ ▷ᵍ A) B
  FUNη-body {Γ} {A} {B} F = APP {A = A} {B = B} (F [ pᵍ {Γ} {A} ]Tmᵍ) (qᵍ {Γ} {A})

  FUNη-body[]₀ : {Γ : GluCtx} {A B : GluTy}
    (F : GluTm Γ (FUN A B)) (γ : GluSub₀ Γ) (m : GluTm₀ A)
    → (FUNη-body {A = A} {B = B} F) [ ⟨_,_⟩₀ {Γ = Γ} {A = A} γ m ]Tm₀
      ≡ APP₀ A B (F [ γ ]Tm₀) m
  FUNη-body[]₀ {Γ} {A} {B} F γ m =
      (FUNη-body {A = A} {B = B} F) [ δ ]Tm₀
    ≡⟨ APP[]₀ {A = A} {B = B} (F [ pᵍ {Γ} {A} ]Tmᵍ) (qᵍ {Γ} {A}) δ ⟩
      APP₀ A B ((F [ pᵍ {Γ} {A} ]Tmᵍ) [ δ ]Tm₀) (qᵍ {Γ} {A} [ δ ]Tm₀)
    ≡⟨ cong (λ f → APP₀ A B f (qᵍ {Γ} {A} [ δ ]Tm₀)) (Tm-∘₀ F (pᵍ {Γ} {A}) δ) ⟩
      APP₀ A B (F [ pᵍ {Γ} {A} ∘₀ δ ]Tm₀) (qᵍ {Γ} {A} [ δ ]Tm₀)
    ≡⟨ cong₂ (APP₀ A B)
         (cong (F [_]Tm₀) (p-⟨⟩₀ {Γ = Γ} {A = A} γ m)) (q-⟨⟩₀ {Γ = Γ} {A = A} γ m) ⟩
      APP₀ A B (F [ γ ]Tm₀) m
    ∎
    where
    δ : GluSub₀ (Γ ▷ᵍ A)
    δ = ⟨_,_⟩₀ {Γ = Γ} {A = A} γ m

  FUN-preserves-η : {Γ : GluCtx} {A B : GluTy}
    (F : GluTm Γ (FUN A B)) → LAM {Γ = Γ} {A = A} {B = B} (FUNη-body {A = A} {B = B} F) ≤ F
  FUN-preserves-η {Γ = Γ} {A = A} {B = B} F =
    GluTm-hom (η⇒ₘ (F °)) λ (γ° , γ∙) →
      Σ≤ (hom-map (λ f → f [ γ° ]Tmₘ) (η⇒ₘ (F °)))
        (HomPΠ-funExt {P = λ f m → ⌞ (A ∙) m ⌟ → ⌞ (B ∙) (appₘ f m) ⌟} λ m →
          HomPΠ-funExt {P = λ f _ → ⌞ (B ∙) (appₘ f m) ⌟} λ m∙ →
            contravariant-universal-from (contravariant-reindex (λ f → appₘ f m) (B .contravariant))
              (pointwise γ° γ∙ m m∙))
    where
    pointwise : (γ° : ⌞ Subₘ εₘ (Γ °) ⌟) (γ∙ : ⌞ (Γ ∙) γ° ⌟)
      (m : ⌞ Tmₘ εₘ (A °) ⌟) (m∙ : ⌞ (A ∙) m ⌟)
      → (LAM {Γ = Γ} {A = A} {B = B} (FUNη-body {A = A} {B = B} F) ∙) γ° γ∙ m m∙
        ≡ contravariant-transport (B .contravariant)
            (hom-map (λ f → appₘ (f [ γ° ]Tmₘ) m) (η⇒ₘ (F °)))
            ((F ∙) γ° γ∙ m m∙)
    pointwise γ° γ∙ m m∙ =
      contravariant-transport-cong (B .contravariant) (tm-thinₘ εₘ (B °))
        refl (cong fst (FUNη-body[]₀ {A = A} {B = B} F (γ° , γ∙) (m , m∙)))
        (β⇒-substₘ (FUNη-body {A = A} {B = B} F °) γ° m)
        (hom-map (λ f → appₘ (f [ γ° ]Tmₘ) m) (η⇒ₘ (F °)))
        (λ i → snd (FUNη-body[]₀ {A = A} {B = B} F (γ° , γ∙) (m , m∙) i))
