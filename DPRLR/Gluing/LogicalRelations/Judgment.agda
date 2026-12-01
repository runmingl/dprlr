open import Cubical.Foundations.Prelude hiding (_∙_)
open import Cubical.Foundations.Structure using (str)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels using (hSet ; isSetΠ2)

open import DPRLR.Simplicial.Hom
open import DPRLR.Simplicial.Contravariant
open import DPRLR.Simplicial.PreorderLocalization
open import DPRLR.Object.Model.Model
open import DPRLR.Cubical.Path using (ΣPath→PathP)

module DPRLR.Gluing.LogicalRelations.Judgment
  {ℓS ℓM : Level} (𝓜 : SimpleCwF ℓS ℓM) where
  open import DPRLR.Gluing.Base 𝓜
  infix 4 _≤ᵍ_
  infixl 30 _∘₀_
  infixl 40 _[_]Tm₀

  record GluCtx : Type (ℓ-max ℓS (ℓ-suc ℓM)) where
    infix 60 _° _∙
    field
      _° : Ctxₘ
      _∙ : ⌞ Subₘ εₘ _° ⌟ → hSet ℓM
      contravariant : isContravariant (λ γ° → ⌞ _∙ γ° ⌟)

  open GluCtx public using (_° ; _∙ ; contravariant)

  record GluSub (Γ Δ : GluCtx) : Type ℓM where
    infix 60 _° _∙
    field
      _° : ⌞ Subₘ (Γ °) (Δ °) ⌟
      _∙ : (γ° : ⌞ Subₘ εₘ (Γ GluCtx.°) ⌟) → ⌞ (Γ ∙) γ° ⌟ → ⌞ (Δ ∙) (_° ∘ₘ γ°) ⌟

  open GluSub public using (_° ; _∙)

  GluSub-isPreorder : (Γ Δ : GluCtx) → isPreorder (GluSub Γ Δ)
  GluSub-isPreorder Γ Δ =
    isPreorder≃
      (isoToEquiv (iso
        (λ (s° , s∙) → record { _° = s° ; _∙ = s∙ })
        (λ s → (s °) , (s ∙))
        (λ _ → refl) (λ _ → refl)))
      (contravariant-total-isPreorder
        {C = λ s° → (γ° : ⌞ Subₘ εₘ (Γ °) ⌟) → ⌞ (Γ ∙) γ° ⌟ → ⌞ (Δ ∙) (s° ∘ₘ γ°) ⌟}
        (sub-localₘ (Γ °) (Δ °))
        (contravariant-Π λ γ° →
          contravariant-Π λ _ →
            contravariant-reindex (λ s° → s° ∘ₘ γ°) (Δ .contravariant))
        (λ s° → isSetΠ2 λ γ° _ → str ((Δ ∙) (s° ∘ₘ γ°))))

  record GluTy : Type (ℓ-max ℓS (ℓ-suc ℓM)) where
    infix 60 _° _∙
    field
      _° : Tyₘ
      _∙ : ⌞ Tmₘ εₘ _° ⌟ → hSet ℓM
      contravariant : isContravariant (λ M° → ⌞ _∙ M° ⌟)

  open GluTy public using (_° ; _∙ ; contravariant)

  record GluTm (Γ : GluCtx) (A : GluTy) : Type ℓM where
    infix 60 _° _∙
    field
      _° : ⌞ Tmₘ (Γ °) (A °) ⌟
      _∙ : (γ° : ⌞ Subₘ εₘ (Γ GluCtx.°) ⌟) (γ∙ : ⌞ (Γ ∙) γ° ⌟)
        → ⌞ (A ∙) (_° [ γ° ]Tmₘ) ⌟

  open GluTm public using (_° ; _∙)

  GluTm-isPreorder : (Γ : GluCtx) (A : GluTy) → isPreorder (GluTm Γ A)
  GluTm-isPreorder Γ A =
    isPreorder≃
      (isoToEquiv (iso
        (λ (m° , m∙) → record { _° = m° ; _∙ = m∙ })
        (λ m → (m °) , (m ∙))
        (λ _ → refl) (λ _ → refl)))
      (contravariant-total-isPreorder
        {C = λ m° → (γ° : ⌞ Subₘ εₘ (Γ °) ⌟) (γ∙ : ⌞ (Γ ∙) γ° ⌟) → ⌞ (A ∙) (m° [ γ° ]Tmₘ) ⌟}
        (tm-localₘ (Γ °) (A °))
        (contravariant-Π λ γ° →
          contravariant-Π λ _ →
            contravariant-reindex (λ m° → m° [ γ° ]Tmₘ) (A .contravariant))
        (λ m° → isSetΠ2 λ γ° _ → str ((A ∙) (m° [ γ° ]Tmₘ))))

  GluSub₀ : GluCtx → Type ℓM
  GluSub₀ Γ = Σ ⌞ Subₘ εₘ (Γ °) ⌟ (λ x → ⌞ (Γ ∙) x ⌟)

  GluTm₀ : GluTy → Type ℓM
  GluTm₀ A = Σ ⌞ Tmₘ εₘ (A °) ⌟ (λ x → ⌞ (A ∙) x ⌟)

  _∘₀_ : {Γ Δ : GluCtx} → GluSub Γ Δ → GluSub₀ Γ → GluSub₀ Δ
  σ ∘₀ (γ° , γ∙) = (σ °) ∘ₘ γ° , (σ ∙) γ° γ∙

  _[_]Tm₀ : {Γ : GluCtx} {A : GluTy} → GluTm Γ A → GluSub₀ Γ → GluTm₀ A
  t [ γ° , γ∙ ]Tm₀ = (t °) [ γ° ]Tmₘ , (t ∙) γ° γ∙

  GluSub-ext : {Γ Δ : GluCtx} {σ τ : GluSub Γ Δ}
    → (p : σ ° ≡ τ °)
    → ((γ : GluSub₀ Γ) → σ ∘₀ γ ≡ τ ∘₀ γ) → σ ≡ τ
  GluSub-ext p e i ° = p i
  (GluSub-ext {Δ = Δ} p e i ∙) γ° γ∙ =
    ΣPath→PathP (sub-setₘ εₘ (Δ °)) (λ j → p j ∘ₘ γ°) (e (γ° , γ∙)) i

  GluTm-ext : {Γ : GluCtx} {A : GluTy} {t u : GluTm Γ A}
    → (p : t ° ≡ u °)
    → ((γ : GluSub₀ Γ) → t [ γ ]Tm₀ ≡ u [ γ ]Tm₀) → t ≡ u
  GluTm-ext p e i ° = p i
  (GluTm-ext {A = A} p e i ∙) γ° γ∙ =
    ΣPath→PathP (tm-setₘ εₘ (A °)) (λ j → p j [ γ° ]Tmₘ) (e (γ° , γ∙)) i

  record _≤ᵍ_ {Γ : GluCtx} {A : GluTy}
    (M N : GluTm Γ A) : Type ℓM where
    infix 60 _° _∙
    field
      _° : M ° ≤ N °
      _∙ : (γ° : ⌞ Subₘ εₘ (Γ GluCtx.°) ⌟) (γ∙ : ⌞ (Γ ∙) γ° ⌟)
        → (λ x → ⌞ (A ∙) x ⌟) ⊢ (M ∙) γ° γ∙
          ≤[ hom-map (λ t → t [ γ° ]Tmₘ) _° ]
          (N ∙) γ° γ∙

  open _≤ᵍ_ public using (_° ; _∙)

  ≤ᵍ→≤ :
    {Γ : GluCtx} {A : GluTy} {M N : GluTm Γ A}
    → M ≤ᵍ N
    → M ≤ N
  ≤ᵍ→≤ {M = M} {N = N} r =
    (λ i →
      record
        { _° = hom-path (r °) i
        ; _∙ = λ γ° γ∙ →
            let (q , _) = (r ∙) γ° γ∙ in q i
        })
    , left
    , right
    where
    left : _ ≡ M
    left i ° = left-endpoint (r °) i
    (left i ∙) γ° γ∙ =
      let (_ , l , _) = (r ∙) γ° γ∙ in l i

    right : _ ≡ N
    right i ° = right-endpoint (r °) i
    (right i ∙) γ° γ∙ =
      let (_ , _ , endpoint) = (r ∙) γ° γ∙ in endpoint i

  ≤→≤ᵍ :
    {Γ : GluCtx} {A : GluTy} {M N : GluTm Γ A}
    → M ≤ N
    → M ≤ᵍ N
  ≤→≤ᵍ h ° = hom-map _° h
  (≤→≤ᵍ h ∙) γ° γ∙ =
    (λ i → (hom-path h i ∙) γ° γ∙)
    , (λ i → (left-endpoint h i ∙) γ° γ∙)
    , (λ i → (right-endpoint h i ∙) γ° γ∙)

  ≤ᵍIso≤ :
    {Γ : GluCtx} {A : GluTy} (M N : GluTm Γ A)
    → Iso (M ≤ᵍ N) (M ≤ N)
  Iso.fun (≤ᵍIso≤ M N) = ≤ᵍ→≤
  Iso.inv (≤ᵍIso≤ M N) = ≤→≤ᵍ
  Iso.rightInv (≤ᵍIso≤ M N) h = refl
  Iso.leftInv (≤ᵍIso≤ M N) r = refl

  ≤ᵍ≃≤ :
    {Γ : GluCtx} {A : GluTy} (M N : GluTm Γ A)
    → (M ≤ᵍ N) ≃ (M ≤ N)
  ≤ᵍ≃≤ M N = isoToEquiv (≤ᵍIso≤ M N)

  GluTm-hom : {Γ : GluCtx} {A : GluTy} {t u : GluTm Γ A}
    → t ° ≤ u °
    → ((γ : GluSub₀ Γ) → t [ γ ]Tm₀ ≤ u [ γ ]Tm₀) → t ≤ u
  GluTm-hom {A = A} {t = t} {u = u} r h = ≤ᵍ→≤ record
    { _° = r
    ; _∙ = λ γ° γ∙ →
        let e = h (γ° , γ∙) in
        subst (λ f → (λ x → ⌞ (A ∙) x ⌟) ⊢ (t ∙) γ° γ∙ ≤[ f ] (u ∙) γ° γ∙)
          (tm-thinₘ εₘ (A °) _ _ (hom-map fst e)
            (hom-map (λ t → t [ γ° ]Tmₘ) r))
          ((λ i → hom-path e i .snd)
          , (λ i → left-endpoint e i .snd)
          , (λ i → right-endpoint e i .snd))
    }
