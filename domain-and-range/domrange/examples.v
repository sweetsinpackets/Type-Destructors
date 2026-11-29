(* The map examples of the paper, on F^DR_<: as printed in Figures 1-3
   (fsub_domrange_full.v).

   Section 3.1, map over Church lists, List A := forall R <: Top. (A -> R -> R) -> R -> R:
     [smapHasType]  the standard map, with two type parameters A and B;
     [dmapHasType]  map : forall F <: Top. F -> List Dom(F) -> List Range(F),
                    with one.
   Section 6.2, one term at three signatures:
     [map1HasType]  mapFst  -- every component named;
     [map3HasType]  mapFst1 -- the function exposed only through Dom(F), Range(F);
     [map2HasType]  mapFst2 -- the pair exposed only through Fst(T), Snd(T).

   Every lemma here is closed under the global context (no axioms). *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import Psatz.
Require Import fsub_domrange_full.
Import STLC.

(* All three maps below have the *same* underlying term: given a function f
   and a pair p, return (f (fst p), snd p). They differ only in how the
   signature exposes the pieces, illustrating that the system can selectively
   reveal structure and compose different projections (Fst/Snd, Dom/Range). *)

Definition mapBody :=
  tabs (tabs (tpair (tapp (tvar 0) (tfst (tvar 1))) (tsnd (tvar 1)))).

(* (1) map1[A, A', B](f : A => A', p : A * B) : (A' * B)
   Fully explicit signature; uses literal pair projections and ordinary
   application. A = TVar 0, A' = TVar 1, B = TVar 2. *)

Definition map1 := ttabs (ttabs (ttabs mapBody)).

Definition map1Type :=
  TAll TAny (TAll TAny (TAll TAny
    (TFun (TFun (TVar 0) (TVar 1))
          (TFun (TPair (TVar 0) (TVar 2))
                (TPair (TVar 1) (TVar 2)))))).

Lemma map1HasType:
  has_type [] [] map1 map1Type.
Proof.
  eapply t_tabs. eapply t_tabs. eapply t_tabs. eapply t_abs. eapply t_abs.
  eapply t_pair.
  eapply t_app. eapply t_var. simpl. eauto.
  eapply t_fst_std. eapply t_var. simpl. eauto.
  eapply t_snd_std. eapply t_var. simpl. eauto.
  all: simpl; try lia; eauto.
Qed.

(* (2) map2[T, A'](f : Fst(T) => A', p : T) : (A' * Snd(T))
   The pair argument is exposed only through the abstract projections
   Fst(T) and Snd(T). T must be a pair type, recorded as its bound
   (T <: TAny * TAny), which is exactly what the dependent t_fst/t_snd
   rules consult via s_tvar. T = TVar 0, A' = TVar 1. *)

Definition map2 := ttabs (ttabs mapBody).

Definition map2Type :=
  TAll (TPair TAny TAny) (TAll TAny
    (TFun (TFun (TFst (TVar 0)) (TVar 1))
          (TFun (TVar 0)
                (TPair (TVar 1) (TSnd (TVar 0)))))).

Lemma map2HasType:
  has_type [] [] map2 map2Type.
Proof.
  eapply t_tabs. eapply t_tabs. eapply t_abs. eapply t_abs.
  eapply t_pair.
  eapply t_app. eapply t_var. simpl. eauto.
  eapply t_fst. eapply t_var. simpl. eauto. eapply s_tvar. simpl. eauto.
  eapply t_snd. eapply t_var. simpl. eauto. eapply s_tvar. simpl. eauto.
  all: simpl; try lia; eauto.
Qed.

(* (3) map3[F, B](f : F, p : (Dom(F) * B)) : (Range(F) * B)
   The function argument is exposed only through Dom(F)/Range(F); f need not
   be revealed as an arrow at all. Application goes through t_app_dom_range,
   and the pair uses literal projections. F = TVar 0, B = TVar 1. *)

Definition map3 := ttabs (ttabs mapBody).

Definition map3Type :=
  TAll TAny (TAll TAny
    (TFun (TVar 0)
          (TFun (TPair (TDom (TVar 0)) (TVar 1))
                (TPair (TRange (TVar 0)) (TVar 1))))).

Lemma map3HasType:
  has_type [] [] map3 map3Type.
Proof.
  eapply t_tabs. eapply t_tabs. eapply t_abs. eapply t_abs.
  eapply t_pair.
  eapply t_app_dom_range. eapply t_var. simpl. eauto.
  eapply t_fst_std. eapply t_var. simpl. eauto.
  eapply t_snd_std. eapply t_var. simpl. eauto.
  all: simpl; try lia; eauto.
Qed.




(* We need no new language constructs: lists are Church-encoded as folds,
   List[A] = forall R. (A -> R -> R) -> R -> R, written with de Bruijn
   *levels*. [r] is the level of the bound result variable R, i.e. the
   number of type binders in scope around the list's own quantifier; [elem]
   is the element type (closed under [r]). *)

Definition TList (elem : ty) (r : nat) : ty :=
  TAll TAny (TFun (TFun elem (TFun (TVar r) (TVar r))) (TFun (TVar r) (TVar r))).


Definition mapFold (r : nat) :=
  tabs (tabs
    (tapp (tapp (ttapp (tvar 1) (TVar r))
                (tabs (tabs (tapp (tapp (tvar 2) (tapp (tvar 0) (tvar 4))) (tvar 5)))))
          (tvar 3))).

(* (A) Standard polymorphic map, for comparison:
   map[A, B](f : A => B, ls : List[A]) : List[B]
   A = TVar 0, B = TVar 1; inside the body the list's R is at level 2. *)

Definition smap := ttabs (ttabs (tabs (tabs (ttabs (mapFold 2))))).

Definition smapType :=
  TAll TAny (TAll TAny
    (TFun (TFun (TVar 0) (TVar 1))
          (TFun (TList (TVar 0) 2) (TList (TVar 1) 2)))).

Lemma smapHasType:
  has_type [] [] smap smapType.
Proof.
  unfold smap, smapType, mapFold, TList.
  eapply t_tabs. eapply t_tabs. eapply t_abs. eapply t_abs.
  eapply t_tabs. eapply t_abs. eapply t_abs.
  eapply t_app.
  2:{ eapply t_var. simpl. reflexivity. }            
  eapply t_app.
  2:{ 
      eapply t_abs. eapply t_abs.
      eapply t_app.
      2:{ eapply t_var. simpl. reflexivity. }         
      eapply t_app.
      eapply t_var. simpl. reflexivity.               
      eapply t_app.                                   
      eapply t_var. simpl. reflexivity.               
      eapply t_var. simpl. reflexivity.               
      all: simpl; intuition lia.
  }
  
  replace (TFun (TFun (TVar 0) (TFun (TVar 2) (TVar 2))) (TFun (TVar 2) (TVar 2)))
     with (subst (TFun (TFun (TVar 0) (TFun (TVar 3) (TVar 3))) (TFun (TVar 3) (TVar 3))) 3 (TVar 2))
     by (simpl; reflexivity).
  eapply t_tapp.
  eapply t_sub.
  eapply t_var. simpl. reflexivity.                   
  eapply s_all. eapply s_any. eapply s_refl.  
  all: simpl; intuition lia.
Qed.



Definition dmap := ttabs (tabs (tabs (ttabs (mapFold 1)))).

Definition dmapType :=
  TAll TAny
    (TFun (TVar 0)
          (TFun (TList (TDom (TVar 0)) 1) (TList (TRange (TVar 0)) 1))).

Lemma dmapHasType:
  has_type [] [] dmap dmapType.
Proof.
  unfold dmap, dmapType, mapFold, TList.
  eapply t_tabs. eapply t_abs. eapply t_abs.
  eapply t_tabs. eapply t_abs. eapply t_abs.
  eapply t_app.
  2:{ eapply t_var. simpl. reflexivity. }            
  eapply t_app.
  2:{ 
      eapply t_abs. eapply t_abs.
      eapply t_app.
      2:{ eapply t_var. simpl. reflexivity. }         
      eapply t_app.
      eapply t_var. simpl. reflexivity.               
      eapply t_app_dom_range.                         
      eapply t_var. simpl. reflexivity.               
      eapply t_var. simpl. reflexivity.               
      all: simpl; intuition lia.
  }
  
  replace (TFun (TFun (TDom (TVar 0)) (TFun (TVar 1) (TVar 1))) (TFun (TVar 1) (TVar 1)))
     with (subst (TFun (TFun (TDom (TVar 0)) (TFun (TVar 2) (TVar 2))) (TFun (TVar 2) (TVar 2))) 2 (TVar 1))
     by (simpl; reflexivity).
  eapply t_tapp.
  eapply t_sub.
  eapply t_var. simpl. reflexivity.                   
  eapply s_all. eapply s_any. eapply s_refl.  
  all: simpl; intuition lia.
Qed.


