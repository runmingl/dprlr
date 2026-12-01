module DPRLR.README where

{-
  Paper guide to the mechanization.

  Checked with Agda 2.8.0 and Cubical 0.9.
-}

{- Section 2 — Modeling Reduction in Syntax ----------------------------- -}

{- Section 2.1.1 — The Directed Interval and Inequality Types. -}
import DPRLR.Simplicial.Interval using
  ( 𝟚 ; 𝟎 ; 𝟏 )

{- Definition 2.1 — Inequality type. -}
import DPRLR.Simplicial.Hom using
  ( _≤_ ; hom-refl )

{- Section 2.1.1, after Definition 2.1 — Monotonicity.
   For any f : X → Y, hom-map f is the monotonicity map from x ≤ x' to f x ≤ f x'. -}
import DPRLR.Simplicial.Hom using
  ( hom-map )

{- Section 2.1.2 — The Reflective Subuniverse of Preorders. -}
import DPRLR.Simplicial.PreorderLocalization using
  ( Preorder )
import DPRLR.Simplicial.Hom using
  ( isThin )
import DPRLR.Simplicial.Segal using
  ( isSegal ; segal-compose )

{- Lemma 2.2 — Directed function extensionality. -}
import DPRLR.Simplicial.Function using
  ( hom-funExt⁻ ; hom-funExt ; hom-funExt≃ )

{- Definition 2.3 — Dependent inequality type. -}
import DPRLR.Simplicial.Hom using
  ( _⊢_≤[_]_ )

{- Lemma 2.4 — Inequalities at Σ-types. -}
import DPRLR.Simplicial.Product using
  ( HomΣ≃ )

{- Section 2.2 — Judgmental Reduction as Directed Structure. -}
import DPRLR.Object.Model.Model using
  ( SimpleCwF )
import DPRLR.Object.Model.Morphism.Base using
  ( SimpleMorphism )

{- Section 2.3.1 — Directed Higher Inductive Types.
   Raw contains the point, equality, and directed inequality constructors. -}
import DPRLR.Object.Syntax.Raw using
  ( Ty ; Ctx ; Sub ; Tm
  ; Bool ; _×ᵗʸ_ ; _⇒ᵗʸ_ ; ε ; _▷_
  ; id ; _∘_ ; ε-sub ; p ; q ; ⟨_,_⟩ ; _[_]Tm
  ; true ; false ; if_then_else_ ; pair ; fst ; snd ; lam ; app
  ; true[] ; false[] ; if[] ; pair[] ; fst[] ; snd[] ; lam[] ; app[]
  ; βif-true ; βif-false ; β×₁ ; β×₂ ; η× ; β⇒ ; η⇒
  )

{- Section 2.3.2 — Inductive Types in the Subuniverse of Preorders. -}
import DPRLR.Object.Syntax.Localized using
  ( Subᴾ ; Tmᴾ
  ; idᴾ ; _∘ᴾ_ ; ε-subᴾ ; pᴾ ; qᴾ ; ⟨_,_⟩ᴾ ; _[_]Tmᴾ
  ; trueᴾ ; falseᴾ ; ifᴾ
  ; pairᴾ ; fstᴾ ; sndᴾ ; lamᴾ ; appᴾ
  ; id-leftᴾ ; id-rightᴾ ; ∘-assocᴾ ; εηᴾ
  ; p-⟨⟩ᴾ ; q-⟨⟩ᴾ ; ▷ηᴾ ; ⟨⟩-∘ᴾ ; Tmᴾ-id ; Tmᴾ-∘
  ; true[]ᴾ ; false[]ᴾ ; if[]ᴾ
  ; pair[]ᴾ ; fst[]ᴾ ; snd[]ᴾ ; lam[]ᴾ ; app[]ᴾ
  ; βif-trueᴾ ; βif-falseᴾ ; β×₁ᴾ ; β×₂ᴾ ; η×ᴾ ; β⇒ᴾ ; η⇒ᴾ
  )

{- Theorem 2.5 — Initiality of the syntax.
   Model packages the localized syntax as a simply typed directed CwF. -}
import DPRLR.Object.Syntax.Model using
  ( SyntaxModel )
import DPRLR.Object.Syntax.Initiality using
  ( syntax-isInitial )

{- Section 3 — Logical Relations Model ---------------------------------- -}

{- Section 3.1 — Semantics of the Judgmental Structure.
   Judgment contains the simply typed glued records used by the model. -}
import DPRLR.Gluing.LogicalRelations.Judgment using
  ( GluCtx ; GluSub ; GluTy ; GluTm )

{- Section 3.2 — Semantics of Products. -}
import DPRLR.Gluing.LogicalRelations.Product using
  ( PROD ; FST ; SND ; FST[] ; SND[] )

{- Definition 3.1 — Contravariant family. -}
import DPRLR.Simplicial.Contravariant using
  ( isContravariant )

{- Definition 3.2 — Contravariant transport. -}
import DPRLR.Simplicial.Contravariant using
  ( contravariant-transport )

{- Lemma 3.3 — Functoriality of transport. -}
import DPRLR.Simplicial.Contravariant using
  ( contravariant-transport-refl ; contravariant-transport-compose )

{- Lemma 3.4 — Universal property of transport. -}
import DPRLR.Simplicial.Contravariant using
  ( contravariant-universal≃ )

{- Lemma 3.5 — Preorder total spaces of contravariant families. -}
import DPRLR.Simplicial.Contravariant using
  ( contravariant-total-isPreorder )

{- Corollary 3.6 — Glued substitutions and terms are preorders. -}
import DPRLR.Gluing.LogicalRelations.Judgment using
  ( GluSub-isPreorder ; GluTm-isPreorder )

{- Section 3.2.2 — Glued Semantics for Product and Pair. -}
import DPRLR.Gluing.LogicalRelations.Product using
  ( PAIR ; PAIR[] )

{- Lemma 3.7 — Contravariance under reindexing. -}
import DPRLR.Simplicial.Contravariant using
  ( contravariant-reindex )

{- Lemma 3.8 — Contravariance under products. -}
import DPRLR.Simplicial.Contravariant using
  ( contravariant-× )

{- Section 3.2.3 — Glued Terms Respect the Directed Quotient. -}
import DPRLR.Gluing.LogicalRelations.Product using
  ( PROD-preserves-β₁ ; PROD-preserves-β₂ )

{- Section 3.2.4 — What If We Have η-Reduction as Well? -}
import DPRLR.Gluing.LogicalRelations.Product using
  ( PROD-preserves-η )

{- Section 3.3 — Semantics of Functions. -}
import DPRLR.Gluing.LogicalRelations.Function using
  ( FUN )

{- Lemma 3.9 — Contravariance under Π-types. -}
import DPRLR.Simplicial.Contravariant using
  ( contravariant-Π )

{- Section 3.3.1 — Substitution Structure. -}
import DPRLR.Gluing.LogicalRelations.Substitution using
  ( εᵍ ; ε-subᵍ ; εηᵍ ; idᵍ ; _∘ᵍ_ ; id-leftᵍ ; id-rightᵍ
  ; _[_]Tmᵍ ; Tm-idᵍ ; Tm-∘ᵍ ; _▷ᵍ_ ; pᵍ ; qᵍ ; ⟨_,_⟩ᵍ
  ; p-⟨⟩ᵍ ; q-⟨⟩ᵍ ; ▷ηᵍ ; ⟨⟩-∘ᵍ
  )

{- Section 3.3.2 — Glued Semantics for Lambda and Application. -}
import DPRLR.Gluing.LogicalRelations.Function using
  ( APP ; LAM ; APP[] ; LAM[] )

{- Section 3.3.3 — Glued Functions Respect the Directed Quotient. -}
import DPRLR.Gluing.LogicalRelations.Function using
  ( FUN-preserves-β ; FUN-preserves-η )

{- Section 3.4 — Semantics of Booleans ( and Canonicity ). -}
import DPRLR.Gluing.LogicalRelations.Bool using
  ( BOOL
  ; TRUE ; FALSE ; IF
  ; TRUE[] ; FALSE[] ; IF[]
  ; IF-preserves-β-true ; IF-preserves-β-false )

{- Lemma 3.10 — Contravariance of representables. -}
import DPRLR.Simplicial.Contravariant using
  ( representable-isContravariant )

{- Section 3.4.1 — Canonicity via the Fundamental Theorem of Logical Relations.
   GluingModel packages the structure used by FTLR. -}
import DPRLR.Gluing.GluingModel using
  ( GluingCwF )
import DPRLR.Gluing.FTLR using
  ( ftlr-section )

{- Corollary 3.11 — Directed Boolean canonicity. -}
import DPRLR.Gluing.FTLR using
  ( bool-canonicityᴾ )

{- Section 4 — Universes and Dependency --------------------------------- -}

{- Definition 4.1 — Discrete type. -}
import DPRLR.Simplicial.Discrete using
  ( isDiscrete ; hom→path )

{- Section 4.2, after Definition 4.1 — Boolean discreteness.
   This is a postulate of the synthetic simplicial layer. -}
import DPRLR.Simplicial.Discrete using
  ( Bool₂-isDiscrete )

{- Lemma 4.2 — Fiberwise discreteness. -}
import DPRLR.Simplicial.Contravariant using
  ( contravariant-fiber-isDiscrete )

{- Lemma 4.4 — Contravariance over a discrete base. -}
import DPRLR.Simplicial.Contravariant using
  ( contravariant-discrete-family )

{- Section 5 — Binary Logical Relations and Parametricity --------------- -}

{- Lemma 5.1 — Binary contravariance.
   Only the implication from contravariance of the binary family to
   contravariance of its one-variable slices is mechanized. -}
import DPRLR.Simplicial.BinaryContravariant using
  ( binary-contravariance )

{- Appendix A — Orthogonality constructions ---------------------------- -}

{- Preorder reflection -}
import DPRLR.Simplicial.Shapes using
  ( Λ² ; Δ² ; ι-horn )
import DPRLR.Simplicial.PathTransitive using
  ( isPathTransitive ; isSegal≡isPathTransitive )
import DPRLR.Simplicial.PreorderLocalization using
  ( isPreorder ; Preorder
  ; isPreorder→isSet ; isPreorder→isThin ; isPreorder→isSegal
  ; isSetThinSegal→isPreorder
  ; Fᴾ ; ∥_∥ᴾ ; ηᴾ ; ∥∥ᴾ-isPreorder
  )

{- Lemma A.2 — Universal property of P. -}
import DPRLR.Simplicial.PreorderLocalization using
  ( ηᴾ-universal )

{- Appendix B — Reference definitions ---------------------------------- -}

{- Lemma B.1 — Contravariance under Σ-types. -}
import DPRLR.Simplicial.Contravariant using
  ( contravariant-Σ )
