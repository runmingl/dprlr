open import Cubical.Foundations.Prelude using (Level ; ℓ-suc ; ℓ-max ; _,_)

open import DPRLR.Object.Model.Model
open import DPRLR.Object.Model.Morphism.Base using (SimpleMorphism)

module DPRLR.Gluing.GluingModel {ℓS ℓM : Level} (𝓜 : SimpleCwF ℓS ℓM) where
  open import DPRLR.Gluing.LogicalRelations.Judgment 𝓜 public
    using (GluCtx ; GluSub ; GluSub-isPreorder ; GluTy ; GluTm ; GluTm-isPreorder ; _° ; _∙ ; contravariant)

  open import DPRLR.Gluing.LogicalRelations.Substitution 𝓜 public
    using
      ( εᵍ
      ; ε-subᵍ ; εηᵍ
      ; idᵍ ; _∘ᵍ_ ; id-leftᵍ ; id-rightᵍ ; ∘-assocᵍ
      ; _[_]Tmᵍ ; Tm-idᵍ ; Tm-∘ᵍ
      ; _▷ᵍ_ ; pᵍ ; qᵍ ; ⟨_,_⟩ᵍ ; p-⟨⟩ᵍ ; q-⟨⟩ᵍ
      ; ▷ηᵍ ; ⟨⟩-∘ᵍ
      )

  open import DPRLR.Gluing.LogicalRelations.Product 𝓜 public
    using
      ( PROD ; PAIR ; FST ; SND
      ; PAIR[] ; FST[] ; SND[]
      ; PROD-preserves-β₁ ; PROD-preserves-β₂ ; PROD-preserves-η
      )

  open import DPRLR.Gluing.LogicalRelations.Function 𝓜 public
    using
      ( FUN ; APP ; LAM
      ; APP[] ; LAM[]
      ; FUN-preserves-β ; FUN-preserves-η
      )

  open import DPRLR.Gluing.LogicalRelations.Bool 𝓜 public
    using
      ( BOOL ; TRUE ; FALSE ; TRUE[] ; FALSE[]
      ; IF ; IF[] ; IF-preserves-β-true ; IF-preserves-β-false
      )

  GluingCwF : SimpleCwF (ℓ-max ℓS (ℓ-suc ℓM)) ℓM
  SimpleCwF.Ctx GluingCwF = GluCtx
  SimpleCwF.Ty GluingCwF = GluTy
  SimpleCwF.Sub GluingCwF Γ Δ = GluSub Γ Δ , GluSub-isPreorder Γ Δ
  SimpleCwF.Tm GluingCwF Γ A = GluTm Γ A , GluTm-isPreorder Γ A
  SimpleCwF.id GluingCwF {Γ = Γ} = idᵍ Γ
  SimpleCwF._∘_ GluingCwF = _∘ᵍ_
  SimpleCwF.id-left GluingCwF = id-leftᵍ
  SimpleCwF.id-right GluingCwF = id-rightᵍ
  SimpleCwF.∘-assoc GluingCwF = ∘-assocᵍ
  SimpleCwF._[_]Tm GluingCwF = _[_]Tmᵍ
  SimpleCwF.Tm-id GluingCwF = Tm-idᵍ
  SimpleCwF.Tm-∘ GluingCwF = Tm-∘ᵍ
  SimpleCwF.ε GluingCwF = εᵍ
  SimpleCwF.ε-sub GluingCwF = ε-subᵍ
  SimpleCwF.εη GluingCwF = εηᵍ
  SimpleCwF._▷_ GluingCwF = _▷ᵍ_
  SimpleCwF.p GluingCwF {A = A} = pᵍ {A = A}
  SimpleCwF.q GluingCwF {Γ = Γ} {A = A} = qᵍ {Γ = Γ} {A = A}
  SimpleCwF.⟨_,_⟩ GluingCwF = ⟨_,_⟩ᵍ
  SimpleCwF.p-⟨⟩ GluingCwF = p-⟨⟩ᵍ
  SimpleCwF.q-⟨⟩ GluingCwF = q-⟨⟩ᵍ
  SimpleCwF.▷η GluingCwF {Γ = Γ} {A = A} = ▷ηᵍ {Γ = Γ} {A = A}
  SimpleCwF.⟨⟩-∘ GluingCwF = ⟨⟩-∘ᵍ
  SimpleCwF.Bool GluingCwF = BOOL
  SimpleCwF.true GluingCwF = TRUE
  SimpleCwF.false GluingCwF = FALSE
  SimpleCwF.if_then_else_ GluingCwF = IF
  SimpleCwF.true[] GluingCwF = TRUE[]
  SimpleCwF.false[] GluingCwF = FALSE[]
  SimpleCwF.if[] GluingCwF = IF[]
  SimpleCwF.βif-true GluingCwF = IF-preserves-β-true
  SimpleCwF.βif-false GluingCwF = IF-preserves-β-false
  SimpleCwF._×ᵗʸ_ GluingCwF = PROD
  SimpleCwF.pair GluingCwF = PAIR
  SimpleCwF.fst GluingCwF {A = A} {B = B} = FST {A = A} {B = B}
  SimpleCwF.snd GluingCwF {A = A} {B = B} = SND {A = A} {B = B}
  SimpleCwF.pair[] GluingCwF = PAIR[]
  SimpleCwF.fst[] GluingCwF {A = A} {B = B} = FST[] {A = A} {B = B}
  SimpleCwF.snd[] GluingCwF {A = A} {B = B} = SND[] {A = A} {B = B}
  SimpleCwF._⇒ᵗʸ_ GluingCwF = FUN
  SimpleCwF.lam GluingCwF {A = A} = LAM {A = A}
  SimpleCwF.app GluingCwF = APP
  SimpleCwF.lam[] GluingCwF {A = A} = LAM[] {A = A}
  SimpleCwF.app[] GluingCwF = APP[]
  SimpleCwF.β⇒ GluingCwF = FUN-preserves-β
  SimpleCwF.η⇒ GluingCwF {A = A} {B = B} = FUN-preserves-η {A = A} {B = B}
  SimpleCwF.β×₁ GluingCwF = PROD-preserves-β₁
  SimpleCwF.β×₂ GluingCwF = PROD-preserves-β₂
  SimpleCwF.η× GluingCwF {A = A} {B = B} = PROD-preserves-η {A = A} {B = B}

  projectGluingMorphism : {ℓAS ℓA : Level} {𝓐 : SimpleCwF ℓAS ℓA}
    → SimpleMorphism 𝓐 GluingCwF → SimpleMorphism 𝓐 𝓜
  projectGluingMorphism f = record
    { sorts = record
      { Tyᶠ = λ A → F.Tyᶠ A ° ; Ctxᶠ = λ Γ → F.Ctxᶠ Γ °
      ; Boolᶠ = λ i → F.Boolᶠ i ° ; ×ᶠ = λ A B i → F.×ᶠ A B i °
      ; ⇒ᶠ = λ A B i → F.⇒ᶠ A B i °
      ; εᶠ = λ i → F.εᶠ i ° ; ▷ᶠ = λ Γ A i → F.▷ᶠ Γ A i ° }
    ; over = record
      { Subᶠ = λ σ → F.Subᶠ σ ° ; Tmᶠ = λ t → F.Tmᶠ t °
      ; idᶠ = λ i → F.idᶠ i ° ; ∘ᶠ = λ τ σ i → F.∘ᶠ τ σ i °
      ; ε-subᶠ = λ i → F.ε-subᶠ i °
      ; pᶠ = λ i → F.pᶠ i ° ; qᶠ = λ i → F.qᶠ i °
      ; ⟨⟩ᶠ = λ σ t i → F.⟨⟩ᶠ σ t i °
      ; []ᶠ = λ t σ i → F.[]ᶠ t σ i °
      ; trueᶠ = λ i → F.trueᶠ i ° ; falseᶠ = λ i → F.falseᶠ i °
      ; ifᶠ = λ b t u i → F.ifᶠ b t u i °
      ; pairᶠ = λ t u i → F.pairᶠ t u i °
      ; fstᶠ = λ t i → F.fstᶠ t i °
      ; sndᶠ = λ t i → F.sndᶠ t i °
      ; lamᶠ = λ t i → F.lamᶠ t i °
      ; appᶠ = λ t u i → F.appᶠ t u i °
      }
    }
    where module F = SimpleMorphism f
