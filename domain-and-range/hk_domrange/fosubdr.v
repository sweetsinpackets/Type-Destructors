(* F^DR_{omega<:} -- higher-kinded F<: (type operators and bounded
   quantification at every kind) with the domain and range projection types
   Dom F and Range F (paper, Appendix A).

   Main results: [fundamental] and [safety]: every well-typed closed term
   evaluates to a value of its type (semantic type soundness and weak
   normalization, proved with a logical relation over a big-step
   call-by-value semantics).
   Axioms: functional and propositional extensionality, and [eq_rect_eq]
   (used by [dependent destruction]).

   Contexts are split three ways: term variables (G), type-variable bounds
   (JT), and type-variable kinds (JK).  Types are related by an equivalence
   [eq_type] (with beta at the type level) and by subtyping [stp]; [s_all] is
   the full rule, so [t_tapp] needs no subtyping premise.  The interpretation
   [val_type] is defined on a kinding derivation [has_kind JK T K] rather
   than on a type, and yields a value predicate of kind K, indexed by a
   selection path at kind KTpe.

   The correspondence with the paper is in ../README.md. *)

Require Import Coq.Lists.List.
Require Import Psatz.
Require Import Coq.Arith.Compare_dec.
Require Import Coq.Arith.Peano_dec.
Require Import Coq.Arith.PeanoNat.
Require Import Coq.Bool.Bool.
Require Import FunctionalExtensionality.
Require Import PropExtensionality.

Import ListNotations.

(* ---------- tactics ---------- *)
Lemma beq_reflect : forall x y, reflect (x = y) (x =? y).
Proof.
  intros x y.
  apply iff_reflect. symmetry. apply Nat.eqb_eq.
Qed.


Lemma blt_reflect : forall x y, reflect (x < y) (x <? y).
Proof.
  intros x y.
  apply iff_reflect. symmetry. apply Nat.ltb_lt.
Qed.

Lemma ble_reflect : forall x y, reflect (x <= y) (x <=? y).
Proof.
  intros x y.
  apply iff_reflect. symmetry. apply Nat.leb_le.
Qed.
#[global] Hint Resolve blt_reflect ble_reflect beq_reflect : bdestruct.

Ltac bdestruct X :=
  let H := fresh in let e := fresh "e" in
                    evar (e: Prop);
                    assert (H: reflect e X); subst e;
                    [eauto with bdestruct
                    | destruct H as [H|H];
                      [ | try first [apply not_lt in H | apply not_le in H] ] ].

(* ---------- environments ---------- *)
Fixpoint update {A} (σ : list A) (l : nat) (v : A) : list A :=
  match σ with
  | [] => σ
  | a :: σ' =>
      if (Nat.eqb l (length σ')) then (v :: σ') else (a :: (update σ' l v ))
  end.

Fixpoint insert {A} (σ : list A) (l : nat) (v : A) : list A :=
  match σ with
  | [] => σ
  | a :: σ' =>
      if (Nat.eqb l (length σ')) then (a :: v :: σ') else (a :: (insert σ' l v ))
  end.

(* Look up a free variable (deBruijn level) in env   *)
Fixpoint indexr {X : Type} (n : nat) (l : list X) : option X :=
  match l with
    | [] => None
    | a :: l' =>
      if (Nat.eqb n (length l')) then Some a else indexr n l'
  end.

Lemma indexr_head : forall {A} {x : A} {xs}, indexr (length xs) (x :: xs) = Some x.
  intros. simpl. destruct (Nat.eqb (length xs) (length xs)) eqn:Heq. auto.
  apply  Nat.eqb_neq  in Heq. contradiction.
Qed.

Lemma indexr_length : forall {A B} {xs : list A} {ys : list B}, length xs = length ys -> forall {x}, indexr x xs = None <-> indexr x ys = None.
Proof.
  intros A B xs.
  induction xs; intros; destruct ys; split; simpl in *; intros; eauto; try lia.
  - inversion H. destruct (PeanoNat.Nat.eqb x (length xs)). discriminate.
    specialize (IHxs _ H2 x). destruct IHxs. auto.
  - inversion H. rewrite <- H2 in H0. destruct (PeanoNat.Nat.eqb x (length xs)). discriminate.
    specialize (IHxs _ H2 x). destruct IHxs. auto.
Qed.

Lemma indexr_skip : forall {A} {x : A} {xs : list A} {i}, i <> length xs -> indexr i (x :: xs) = indexr i xs.
Proof.
  intros.
  rewrite <- PeanoNat.Nat.eqb_neq in H. auto.
  simpl. rewrite H. reflexivity.
Qed.

Lemma indexr_skips : forall {A} {xs' xs : list A} {i}, i < length xs -> indexr i (xs' ++ xs) = indexr i xs.
  induction xs'; intros; intuition.
  replace ((a :: xs') ++ xs) with (a :: (xs' ++ xs)).
  rewrite indexr_skip. eauto. rewrite app_length. lia. auto.
Qed.

Lemma indexr_var_some :  forall {A} {xs : list A} {i}, (exists x, indexr i xs = Some x) <-> i < length xs.
Proof.
  induction xs; intros; split; intros. inversion H. inversion H0.
  inversion H. inversion H. simpl in H0. destruct (PeanoNat.Nat.eqb i (length xs)) eqn:Heq.
  apply  Nat.eqb_eq  in Heq. rewrite Heq. auto. inversion H.
  simpl in H. rewrite Heq in H. apply IHxs in H. simpl. lia.
  simpl. destruct (PeanoNat.Nat.eqb i (length xs)) eqn:Heq.
  exists a. reflexivity. apply  Nat.eqb_neq  in Heq. simpl in H.
  apply IHxs. lia.
Qed.

(* easier to use for assumptions without existential quantifier *)
Lemma indexr_var_some' :  forall {A} {xs : list A} {i x}, indexr i xs = Some x -> i < length xs.
Proof.
  intros. apply indexr_var_some. exists x. auto.
Qed.

Lemma indexr_var_none :  forall {A} {xs : list A} {i}, indexr i xs = None <-> i >= length xs.
Proof.
  induction xs; intros; split; intros.
  simpl in *. lia. auto.
  simpl in H.
  destruct (PeanoNat.Nat.eqb i (length xs)) eqn:Heq.
  discriminate. apply IHxs in H. apply  Nat.eqb_neq  in Heq. simpl. lia.
  assert (Hleq: i >= length xs). {
    simpl in H. lia.
  }
  apply IHxs in Hleq. rewrite <- Hleq.
  apply indexr_skip. simpl in H. lia.
Qed.

Lemma indexr_insert_ge : forall {A} {xs xs' : list A} {x} {y}, x >= (length xs') -> indexr x (xs ++ xs') = indexr (S x) (xs ++ y :: xs').
  induction xs; intros.
  - repeat rewrite app_nil_l. pose (H' := H).
    rewrite <- indexr_var_none in H'.
    rewrite H'. symmetry. apply indexr_var_none. simpl. lia.
  - replace ((a :: xs) ++ xs') with (a :: (xs ++ xs')); auto.
    replace ((a :: xs) ++ y :: xs') with (a :: (xs ++ y :: xs')); auto.
    simpl. replace (length (xs ++ y :: xs')) with (S (length (xs ++ xs'))).
    destruct (Nat.eqb x (length (xs ++ xs'))) eqn:Heq; auto.
    repeat rewrite app_length. simpl. lia.
Qed.

Lemma indexr_insert_lt : forall {A} {xs xs' : list A} {x} {y}, x < (length xs') -> indexr x (xs ++ xs') = indexr x (xs ++ y :: xs').
  intros.
  rewrite indexr_skips; auto.
  erewrite indexr_skips.
  erewrite indexr_skip. auto.
  lia. simpl. lia.
Qed.

Lemma indexr_insert:  forall {A} {xs xs' : list A} {y}, indexr (length xs') (xs ++ y :: xs') = Some y.
  intros. induction xs.
  - replace ([] ++ y :: xs') with (y :: xs'); auto. apply indexr_head.
  - simpl. rewrite IHxs. rewrite app_length. simpl.
    destruct (PeanoNat.Nat.eqb (length xs') (length xs + S (length xs'))) eqn:Heq; auto.
    apply  Nat.eqb_eq  in Heq. lia.
Qed.

Lemma update_length : forall {A} {σ : list A} {l v}, length σ = length (update σ l v).
  induction σ; simpl; intuition.
  destruct (Nat.eqb l (length σ)) eqn:Heq; intuition.
  simpl. congruence.
Qed.

Lemma extends_length: forall {A} (H' H: list A), length H <= length (H' ++ H).
Proof.  intros. induction H'; simpl. auto. lia.
Qed.
#[global] Hint Resolve extends_length : core.

Lemma indexr_extend : forall  {A} (H' H: list A) x (v:A),
    indexr x H = Some v <-> indexr x (H'++H) = Some v /\ x < length H.
Proof.
    intros. split; intros; intuition; auto.
    apply indexr_var_some' in H0 as H0'.
    assert (Nat.eqb x (length H) = false) as E. eapply  Nat.eqb_neq; eauto. lia.
    rewrite indexr_skips; auto.
    apply indexr_var_some' in H0. auto.
    rewrite <- H1. rewrite indexr_skips; auto.
 Qed.

Lemma indexr_extend1: forall {A} (H: list A) x v (vx: A),
    indexr x H = Some v <-> indexr x (vx::H) = Some v /\ x < length H.
Proof.
    intros. split; intros.
    eapply indexr_extend with (H' := [vx]) in H0. intuition.
    erewrite indexr_extend with (H' := [vx]); eauto.
Qed.

Lemma update_indexr_miss : forall {A} {σ : list A} {l v l'}, l <> l' ->  indexr l' (update σ l v) = indexr l' σ.
  induction σ; simpl; intuition.
  destruct (Nat.eqb l (length σ)) eqn:Hls; destruct (Nat.eqb l' (length σ)) eqn:Hl's.
  apply  Nat.eqb_eq  in Hls. apply  Nat.eqb_eq  in Hl's. rewrite <- Hl's in Hls. contradiction.
  simpl. rewrite Hl's. auto.
  simpl. rewrite <- update_length. rewrite Hl's. auto.
  simpl. rewrite <- update_length. rewrite Hl's. apply IHσ. auto.
Qed.

Lemma update_indexr_hit : forall {A} {σ : list A} {l v}, l < length σ -> indexr l (update σ l v) = Some v.
  induction σ; simpl; intuition. lia.
  destruct (Nat.eqb l (length σ)) eqn:Hls.
  apply  Nat.eqb_eq  in Hls. rewrite Hls. apply indexr_head.
  simpl. rewrite <- update_length. rewrite Hls. apply  Nat.eqb_neq  in Hls.
  apply IHσ. lia.
Qed.

Lemma update_commute : forall {A} {σ : list A} {i j vi vj}, i <> j -> (update (update σ i vi) j vj) = (update (update σ j vj) i vi).
  induction σ; simpl; intuition.
  destruct (Nat.eqb i (length σ)) eqn:Heq.
  - assert (Heq' : Nat.eqb j (length σ) = false).
    apply  Nat.eqb_eq  in Heq. rewrite  Nat.eqb_neq . lia.
    rewrite Heq'. simpl. rewrite Heq'. rewrite <- update_length.
    rewrite Heq. auto.
  - destruct (Nat.eqb j (length σ)) eqn:Heq'; simpl.
    all: repeat rewrite <- update_length.
    all: rewrite Heq. all: rewrite Heq'. auto.
    rewrite IHσ; auto.
Qed.

Lemma update_inv : forall {A} {l : list A} {i v}, i > length l -> update l i v = l.
Proof.
  induction l; intros; simpl; auto.
  bdestruct (i =? length l). simpl in H. lia.
  bdestruct (i <? length l). simpl in H. lia.
  assert (length l < i) by lia. f_equal. apply IHl. auto.
Qed.

Lemma indexr_skips' : forall {A} {xs xs' : list A} {i}, i >= length xs -> indexr i (xs' ++ xs) = indexr (i - length xs) xs'.
  induction xs; intros; intuition.
  - rewrite app_nil_r. simpl. rewrite Nat.sub_0_r. auto.
  - simpl in *. destruct i; try lia.
    rewrite <- indexr_insert_ge; try lia.
    rewrite IHxs. simpl. auto. lia.
Qed.

Fixpoint delete_nth (n : nat) {A} (l : list A) : list A :=
  match l with
  | nil       => nil
  | cons x xs => if (Nat.eqb n (length xs)) then xs else x :: (delete_nth n xs)
  end.


(* =================================== *)


Module STLC.

(* ---------- language syntax ---------- *)

Notation "‖ x ‖" := (length x) (at level 10). (* \Vert *)

Definition id := nat.

Inductive kn : Type :=
  | KTpe : kn
  | KArr : kn -> kn -> kn
.

(*
  Top at a higher kind is the TaPL macro, TopK (KArr K1 K2) := λX::K1. TopK K2,
  not a type former of its own, so it needs no interpretation of its own
  ([vt_any] is defined at KTpe only).  Type operators carry no bound (TTAbs
  binds X :: K, not X <: U), so TopK K is needed only as the bound recorded for
  an operator's variable ([s_abs]); [s_top] relates types of kind KTpe to TTop,
  and no rule relates an arbitrary T :: K to TopK K.
*)
Inductive ty : Type :=
  | TBool  : ty
  | TTop   : ty       (* Top[K] *)
  | TBot   : ty
  | TVar   : id -> ty
  | TFun   : ty -> ty -> ty
  | TAll   : ty -> ty -> ty (* ∀X <: T. T *)
  | TTAbs  : kn -> ty -> ty (* λX :: K. T *)
  | TTApp  : ty -> ty -> ty
  | TDom   : ty -> ty
  | TRange : ty -> ty
.

(* macro to compute Top[K] *)
Fixpoint TopK (K : kn) : ty :=
  match K with
  | KTpe => TTop
  | KArr K1 K2 => TTAbs K1 (TopK K2)
  end
.

Fixpoint BotK (K : kn) : ty :=
  match K with
  | KTpe => TBot
  | KArr K1 K2 => TTAbs K1 (BotK K2)
  end
.

Inductive tm : Type :=
  | ttrue  : tm
  | tfalse : tm
  | tvar   : id -> tm
  | tapp   : tm -> tm -> tm
  | tabs   : tm -> tm
  | ttapp  : tm -> ty -> tm
  | ttabs  : tm -> tm
.

Inductive vl: Type :=
  | vbool  :  bool -> vl
  | vabs   :  list vl -> tm -> vl
  | vtabs  :  list vl -> tm -> vl
.

(* Environments: values (venv), types of term variables (tenv), upper bounds
   of type variables (ktenv), and kinds of type variables (kkenv). *)
Definition venv := list vl.
Definition tenv := list ty.
Definition ktenv := list ty.  (* upper bound *)
Definition kkenv := list kn.  (* kind *)

#[global] Hint Unfold venv.
#[global] Hint Unfold tenv.
#[global] Hint Unfold ktenv.
#[global] Hint Unfold kkenv.


(* ---------- operational semantics ---------- *)

Fixpoint teval(n: nat)(env: venv)(t: tm){struct n}: option (option vl) :=
  match n with
    | 0 => None
    | S n =>
      match t with
      | ttrue      => Some (Some (vbool true))
      | tfalse     => Some (Some (vbool false))
      | tvar x     => Some (indexr x env)
      | tabs y     => Some (Some (vabs env y))
      | ttabs y    => Some (Some (vtabs env y))
      | tapp ef ex   =>
          match teval n env ef with
          | None => None
          | Some None => Some None
          | Some (Some (vbool _)) => Some None
          | Some (Some (vtabs env2 ey)) => Some None
          | Some (Some (vabs env2 ey)) =>
              match teval n env ex with
              | None => None
              | Some None => Some None
              | Some (Some vx) =>
                  teval n (vx::env2) ey
              end
          end
      | ttapp ef T1   =>
          match teval n env ef with
          | None => None
          | Some None => Some None
          | Some (Some (vbool _)) => Some None
          | Some (Some (vabs env2 ey)) => Some None
          | Some (Some (vtabs env2 ey)) =>
              teval n env2 ey
          end
      end
  end.

Definition tevaln env e v := exists nm, forall n, n > nm -> teval n env e = Some (Some v).


(* ---------- substitution on types ---------- *)

(*
  Why splice at k?
  consider [$0 : k'] |- TAll. $1[$0],   $0 is free, $1 is bound
  if we insert something at context length, i.e.
    [$1 : _] |- splice 1 1 (TAll. $1[$0]) = TAll. $2[$0]
  [$2 : k, $1 : _, $0 : k'] |- $2[$0] is correct
*)

(*
  if we have [Top] |- TAll $0 $1, and we insert at edge, splice 1 1 (TAll $0 $1) = TAll $0 $2, which is ok, so we splice at the same i
*)
Fixpoint splice (i: nat) (n:nat) (t: ty): ty :=
  match t with
  | TBool         => TBool
  | TTop          => TTop
  | TBot          => TBot
  | TVar x        => TVar (if x <? i then x else x + n)
  | TFun t1 t2    => TFun (splice i n t1) (splice i n t2)
  | TAll t1 t2    => TAll (splice i n t1) (splice i n t2)
  | TTAbs k t     => TTAbs k (splice i n t)
  | TTApp t1 t2   => TTApp (splice i n t1) (splice i n t2)
  | TDom t        => TDom (splice i n t)
  | TRange t      => TRange (splice i n t)
end.


(*
  Why splice? Because it's an encoding with ONLY free vars, which is different from local nameless: we don't have bound variables, all variables are free variables.
  Thus, the free var is dependent on the "current" context length. Namely, when we enter the body of TAbs/TAll, the context extends, so the substitution need splice
  For example, [0: TAll.$0] |- TAll.$0 [$1], here the $0 inside is not the bound, while the $1 is the bound
  if we substitute $0 with TAll.$0 (here the $0 is its bound), we get
  [] |- TAll. (TAll. $1) [$0], here the $1 is bound, $0 is unspliced by subst

  So that's why we have to splice in subst, because the order of free var is changed.

  It behaves like splice/unsplice after substitution in local nameless, but we don't assume an empty context in LR.

  NOTE: the bound context J stores types, so whenever we append a type, we must splice the entire list,
  saying that: |J| = 2, say T_id = TAll TTop $2, and assuming J[0] is also this type, then when we want to append T_id to J by T_id :: J of length 3, now it should:
    - become TAll TTop $3, both for J[0] or J[3] (T_id)
    - only apply splice to variables >= 2, i.e. apply splice |J| 1

  Example: [Top, TAll Top $2] |- TAll Top $2, typing body, [Top, Top, TAll Top $3] |- $2 : ..., so we don't splice the type being typed

  That is, when we want to form a new context  T :: J, we need to do map (splice |J| 1) (T :: J), pack into an operation
*)

Definition J_cons T J := map (splice (‖J‖) 1) (T :: J).
Notation "a :+: b" := (J_cons a b) (at level 10).

Notation "t ↑ n" := (splice n 1 t) (at level 10).
Notation "l ↑ᵐ n" := (map (splice n 1) l) (at level 10).

(* using x-1 instead of Pred *)
Fixpoint subst (t: ty) (i: nat) (u:ty): ty :=
  match t with
  | TBool         => TBool
  | TTop          => TTop
  | TBot          => TBot
  | TVar x        => if Nat.eq_dec x i then u else TVar (if x <? i then x else x-1)
  | TFun t1 t2    => TFun (subst t1 i u) (subst t2 i u)
  | TAll t1 t2    => TAll (subst t1 i u) (subst t2 i (splice i 1 u))
  | TTAbs k t     => TTAbs k (subst t i (splice i 1 u))
  | TTApp t1 t2   => TTApp (subst t1 i u) (subst t2 i u)
  | TDom t        => TDom (subst t i u)
  | TRange t      => TRange (subst t i u) 
end.

(* ---------- kinding ---------- *)

(* Kinding takes only the kind context JK: bounds play no role in kinding. *)
Inductive has_kind JK : ty -> kn -> Type :=
| k_bool:
    has_kind JK TBool KTpe
| k_top:
    has_kind JK (TTop) KTpe
| k_bot:
    has_kind JK TBot KTpe
| k_var: forall x K,
    indexr x JK = Some K ->
    has_kind JK (TVar x) K
| k_fun: forall T1 T2,
    has_kind JK T1 KTpe ->
    has_kind JK T2 KTpe ->
    has_kind JK (TFun T1 T2) KTpe
| k_all: forall T1 T2 K1,
    has_kind JK T1 K1 ->
    has_kind (K1 :: JK) T2 KTpe ->
    has_kind JK (TAll T1 T2) KTpe
| k_tabs: forall K1 T2 K2,
    has_kind ((K1) :: JK) T2 K2 ->
    has_kind JK (TTAbs K1 T2) (KArr K1 K2)
| k_tapp: forall TF TX K1 K2,
    has_kind JK TF (KArr K1 K2) ->
    has_kind JK TX K1 ->
    has_kind JK (TTApp TF TX) K2
| k_dom: forall T, 
    has_kind JK T KTpe ->
    has_kind JK (TDom T) KTpe
| k_range: forall T,
    has_kind JK T KTpe ->
    has_kind JK (TRange T) KTpe
.

Lemma hask_TopK K: forall J,
  has_kind J (TopK K) K.
Proof.
  induction K; intros; simpl. constructor. constructor. auto.
Qed.

Lemma TopK_splice : forall K a b,
  TopK K = splice a b (TopK K).
Proof.
  induction K; intros. simpl; auto.
  simpl. f_equal. apply IHK2.
Qed.


(* ============ Equivalence of Types ========= *)

(* Type equivalence, as in TaPL, is not restricted to one kind.  It takes only
   the kind context J: q_tall and q_beta need kinding witnesses, and
   substitution needs only the length of J. *)
Inductive eq_type J : ty -> ty -> Type :=
| q_refl: forall T,
    eq_type J T T
(* q_symm makes eq_type symmetric, so lemmas about it are stated in both
   directions (e.g. [eq_type_preserve_kind]). *)
| q_symm: forall T1 T2,
    eq_type J T1 T2 ->
    eq_type J T2 T1
| q_trans: forall T1 T2 T3,
    eq_type J T1 T2 ->
    eq_type J T2 T3 ->
    eq_type J T1 T3
| q_fun: forall T1 T2 T1' T2',
    eq_type J T1 T1' ->
    eq_type J T2 T2' ->
    eq_type J (TFun T1 T2) (TFun T1' T2')
| q_tall : forall T1 T1' T2 T2' K1,
    eq_type J T1 T1' ->
    has_kind J T1 K1 ->
    eq_type (K1::J) T2 T2' ->
    eq_type J (TAll T1 T2) (TAll T1' T2')
| q_tabs: forall T2 T2' K1,
    eq_type (K1 :: J) T2 T2' ->
    eq_type J (TTAbs K1 T2) (TTAbs K1 T2')
| q_tapp: forall T1 T2 T1' T2',
    eq_type J T1 T1' ->
    eq_type J T2 T2' ->
    eq_type J (TTApp T1 T2) (TTApp T1' T2')
| q_beta: forall T1 T2 K1,
    has_kind J T1 K1 ->
    eq_type J (TTApp (TTAbs K1 T2) T1) (subst T2 (‖J‖) (splice (‖J‖) 0 T1))
| q_dom_refl : forall T1 T2,
    eq_type J T1 T2 ->
    eq_type J (TDom T1) (TDom T2)
| q_range_refl : forall T1 T2,
    eq_type J T1 T2 ->
    eq_type J (TRange T1) (TRange T2)
| q_dom : forall T1 T2,
    has_kind J T1 KTpe ->
    has_kind J T2 KTpe ->
    eq_type J (TDom (TFun T1 T2)) T1
| q_range : forall T1 T2,
    has_kind J T1 KTpe ->
    has_kind J T2 KTpe ->
    eq_type J (TRange (TFun T1 T2)) T2
.

(* subtyping relation *)
Inductive stp JT JK : ty -> ty -> Type :=
| s_bool :
    stp JT JK TBool TBool
| s_trans: forall T1 T2 T3 K,
    stp JT JK T1 T2 ->
    stp JT JK T2 T3 ->
    has_kind JK T2 K ->
    stp JT JK T1 T3
| s_top : forall T,
  (* as in TaPL, only at kind KTpe *)
    has_kind JK T KTpe ->
    stp JT JK T (TTop)
| s_bot : forall T,
    has_kind JK T KTpe ->
    stp JT JK TBot T
| s_fun : forall S1 S2 T1 T2,
    stp JT JK T1 S1 ->
    stp JT JK S2 T2 ->
    stp JT JK (TFun S1 S2) (TFun T1 T2)
| s_var_refl : forall x,
    stp JT JK (TVar x) (TVar x)
| s_var: forall x T K,
    indexr x JT = Some T ->
    has_kind JK T K ->
    stp JT JK (TVar x) T
| s_all: forall U1 U2 K1 S2 T2,
    has_kind JK U2 K1 ->
    stp JT JK U2 U1 ->
    stp (U2 :+: JT) (K1 :: JK) S2 T2 ->
    stp JT JK (TAll U1 S2) (TAll U2 T2)
| s_abs: forall K1 S2 T2,
    stp ((TopK K1) :+: JT) (K1 :: JK) S2 T2 ->
    stp JT JK (TTAbs K1 S2) (TTAbs K1 T2)
| s_app: forall S1 T1 U,
    stp JT JK S1 T1 ->
    stp JT JK (TTApp S1 U) (TTApp T1 U)
| s_eq: forall K T1 T2,
    has_kind JK T1 K ->
    has_kind JK T2 K ->
    eq_type (JK) T1 T2 ->
    stp JT JK T1 T2
(* congruence rules for range and dom *)
| s_dom : forall T1 T2,
    stp JT JK T2 T1 -> 
    has_kind JK T2 KTpe ->
    stp JT JK (TDom T1) (TDom T2)
| s_range : forall T1 T2,
    stp JT JK T1 T2 ->
    has_kind JK T1 KTpe ->
    stp JT JK (TRange T1) (TRange T2)
.



Inductive has_type : tenv -> ktenv -> kkenv -> tm -> ty -> Type :=
| t_true: forall G JT JK,
    has_type G JT JK ttrue TBool
| t_false: forall G JT JK,
    has_type G JT JK tfalse TBool
| t_var: forall x G JT JK T,
    indexr x G = Some T ->
    has_type G JT JK (tvar x) T

| t_abs: forall G JT JK t T1 T2,
    has_type (T1 :: G) JT JK t T2 ->
    has_kind JK T1 KTpe ->
    has_kind JK T2 KTpe ->
    has_type G JT JK (tabs t) (TFun T1 T2)
| t_app: forall G JT JK f t T1 T2,
    has_type G JT JK f (TFun T1 T2) ->
    has_type G JT JK t T1 ->
    has_type G JT JK (tapp f t) T2

| t_tabs: forall G JT JK t U K1 T2,
    has_type (map (splice (length JT) 1) G) (U :+: JT) (K1 :: JK) t T2 ->
    has_kind JK U K1 ->
    has_kind (K1 :: JK) T2 KTpe ->
    has_type G JT JK (ttabs t) (TAll U T2)

| t_tapp: forall G JT JK f T1 T2,
    has_type G JT JK f (TAll T1 T2) ->
    (* instantiates at the bound itself; a smaller argument first lowers the
       bound through s_all *)
    has_type G JT JK (ttapp f T1) (subst T2 (length JT) T1)

| t_sub : forall G JT JK t T1 T2,
    has_type G JT JK t T1 ->
    stp JT JK T1 T2 ->
    has_kind JK T2 KTpe ->
    has_type G JT JK t T2

(* non-standard dom and range types *)
| t_app_dom_range : forall G JT JK f t TF,
    has_type G JT JK f TF ->
    has_type G JT JK t (TDom TF) ->
    has_type G JT JK (tapp f t) (TRange TF)
.

#[export] Hint Constructors ty: core.
#[export] Hint Constructors tm: core.
#[export] Hint Constructors vl: core.

#[export] Hint Constructors option: core.
#[export] Hint Constructors list: core.


(* Syntactic well-formedness *)

Definition WfΔ JT JK := 
  prod (length JT = length JK) 
  (forall x T, indexr x JT = Some T ->
    { K : kn & prod         (* symbol will be interpreted as Nat.mul *)
      (indexr x JK = Some K)
      (has_kind JK T K) }).
(* use destruct and existT *)



(* ---------- other helper lemmas  ---------- *)

Lemma indexr_map: forall {A B} (M: list A) x v (f: A -> B),
    indexr x M = v ->
    indexr x (map f M) = (match v with Some v => Some (f v) | None => None end).
Proof.
  intros ? ? M. induction M; intros.
  simpl. destruct v; intuition. inversion H.
  simpl in *. rewrite map_length.
  bdestruct (x =? length M). subst v. congruence. eauto.
Qed.

Lemma indexr_map': forall {A B} (M: list A) x v (f: A -> B),
    indexr x (map f M) = Some v ->
    exists v', indexr x M = Some v' /\ v = f v'.
Proof.
  intros. erewrite indexr_map in H.
  2: { eapply indexr_var_some' in H. rewrite map_length in H.
       eapply indexr_var_some in H. destruct H. eauto. }
  remember (indexr x M). destruct o. inversion H.
  eexists. intuition. inversion H.
Qed.

(*
  A Type-valued variant: a Prop such as "exists v', ..." cannot be eliminated
  to build data in Type, and val_kind K (e.g. tpe : vl -> list sel -> Prop)
  lives in Type, so lemmas that build such values are stated in Type.
*)
Lemma indexr_map'': forall {A B} (M: list A) x v (f: A -> B),
    indexr x (map f M) = Some v ->
    { v' : A | indexr x M = Some v' /\ v = f v' }.
Proof.
  intros. erewrite indexr_map in H.
  2: { eapply indexr_var_some' in H. rewrite map_length in H.
       eapply indexr_var_some in H. destruct H. eauto. }
  remember (indexr x M). destruct o. inversion H.
  exists a. intuition. inversion H.
Defined.

Lemma map_map: forall {A B C} (M: list A) (f: A -> B) (g: B -> C),
    map g (map f M) = map (fun vt => g(f(vt))) M.
Proof.
  intros ? ? ? M. induction M. intros. simpl. eauto.
  intros. simpl in *. rewrite IHM. eauto.
Qed.

Lemma indexr_splice_gt: forall{X} x (G1 G3: list X) T ,
  indexr x (G3 ++ G1) = Some T ->
  x >= length G1 ->
  forall G2,
  indexr (x + (length G2))(G3 ++ G2 ++ G1) = Some T.
Proof.
  intros.
  induction G3; intros; simpl in *.
  + apply indexr_var_some' in H as H'. lia.
  + bdestruct (x =? length (G3 ++ G1)); intuition.
    - subst. inversion H. subst.
      bdestruct (length (G3 ++ G1) + length G2 =? length (G3 ++ G2 ++ G1)); intuition.
      repeat rewrite app_length in H1. lia.
    - bdestruct (x + length G2 =? length (G3 ++ G2 ++ G1)); intuition.
      apply indexr_var_some' in H2. lia.
Qed.

Lemma indexr_splice: forall{X} (H2' H2 HX: list X) x,
  indexr (if x <? length H2 then x else x + length HX) (H2' ++ HX ++ H2) =
  indexr x (H2' ++ H2).
Proof.
  intros.
  bdestruct (x <? length H2); intuition.
  repeat rewrite indexr_skips; auto. rewrite app_length. lia.
  bdestruct (x <? length (H2' ++ H2)).
  apply indexr_var_some in H0 as H0'.
  destruct H0' as [T H0']; intuition.
  rewrite H0'. apply indexr_splice_gt; auto.
  apply indexr_var_none in H0 as H0'. rewrite H0'.
  assert (x + length HX >= (length (H2' ++ HX ++ H2))). {
    repeat rewrite app_length in *. lia.
  }
  rewrite indexr_var_none. auto.
Qed.

Lemma indexr_splice1: forall{X} (H2' H2: list X) x y,
  indexr (if x <? length H2 then x else (S x)) (H2' ++ y :: H2) =
  indexr x (H2' ++ H2).
Proof.
  intros.
  specialize (indexr_splice H2' H2 [y] x); intuition.
  simpl in *. replace (x +1) with (S x) in H. auto. lia.
Qed.

Lemma indexr_splice2: forall{X} (H2' H2: list X) x y,
  x <> length H2 ->
  indexr x (H2' ++ y :: H2) =
  indexr (if x <? length H2 then x else x-1) (H2' ++ H2).
Proof.
  intros.
  specialize (indexr_splice H2' H2 [y] (if x <? length H2 then x else x -1)); intuition. simpl in *.
  bdestruct (x <? length H2). eauto.
  bdestruct (x <? length H2). eauto. lia.
  bdestruct (x-1 <? length H2). lia.
  replace x with (x-1+1) at 1. 2: lia. eauto.
Qed.

Lemma splice_acc: forall e1 a b c,
  splice a c (splice a b e1) =
  splice a (c+b) e1.
Proof. induction e1; intros; simpl; intuition.
  + bdestruct (i <? a); intuition.
    bdestruct (i <? a); intuition.
    bdestruct (i+b <? a); intuition.
  + specialize (IHe1_1 a b c). specialize (IHe1_2 a b c).
    rewrite IHe1_1. rewrite IHe1_2. auto.
  + specialize (IHe1_1 a b c). specialize (IHe1_2 a b c).
    rewrite IHe1_2. rewrite IHe1_1. auto.
  + specialize (IHe1 a b c).
    rewrite IHe1. auto.
  + specialize (IHe1_1 a b c). specialize (IHe1_2 a b c).
    rewrite IHe1_1. rewrite IHe1_2. auto.
  + rewrite IHe1; auto.
  + rewrite IHe1; auto.
Qed.

Lemma splice_acc': forall e1 a b c,
  splice (b+a) c (splice a b e1) =
  splice a (c+b) e1.
Proof. induction e1; intros; simpl; intuition.
  + bdestruct (i <? a); intuition.
    bdestruct (i <? a); intuition.
    bdestruct (i <? b+a); intuition.
    bdestruct (i + b <? b + a); intuition.
  + specialize (IHe1_1 a b c). specialize (IHe1_2 a b c).
    rewrite IHe1_1. rewrite IHe1_2. auto.
  + specialize (IHe1_2 a b c).
    rewrite IHe1_2. rewrite IHe1_1. auto.
  + specialize (IHe1 a b c).
    rewrite IHe1. auto.
  + specialize (IHe1_1 a b c). specialize (IHe1_2 a b c).
    rewrite IHe1_1. rewrite IHe1_2. auto.
  + rewrite IHe1; auto.
  + rewrite IHe1; auto.
Qed.

Lemma splice_zero: forall e1 a,
  (splice a 0 e1) = e1.
Proof. intros. induction e1; simpl; intuition.
  + bdestruct (i <? a); intuition.
  + rewrite IHe1_1. rewrite IHe1_2. auto.
  + rewrite IHe1_1. rewrite IHe1_2. auto.
  + rewrite IHe1. auto.
  + rewrite IHe1_1. rewrite IHe1_2. auto.
  + rewrite IHe1; auto.
  + rewrite IHe1; auto.
Qed.



(* ---------- other helper lemmas  ---------- *)

Lemma tevaln_unique: forall H1 e1 v1 v1',
    tevaln H1 e1 v1 ->
    tevaln H1 e1 v1' ->
    v1 = v1'.
Proof.
  intros.
  destruct H as [n1 ?].
  destruct H0 as [n2 ?].
  assert (1+n1+n2 > n1) as A1. lia.
  assert (1+n1+n2 > n2) as A2. lia.
  specialize (H _ A1).
  specialize (H0 _ A2).
  congruence.
Qed.


Require Import Coq.Program.Equality.


(* uniqueness of kinds and of kinding derivations, used for proof irrelevance
   of [val_type] *)

Lemma hk_unique': forall GV T K1
  (a: has_kind GV T K1) K2
  (b: has_kind GV T K2), K1 = K2.
Proof.
  intros GV T K1 a.
  induction a; intros K2' b; inversion b; subst; intros.
  - eauto.
  - congruence.
  - congruence.
  - congruence.
  - eauto.
  - eauto.
  - specialize (IHa _ H2).
    subst. eauto.
  - specialize (IHa2 _ H3).
    subst.
    specialize (IHa1 _ H1).
    congruence.
  - auto.
  - auto.
Qed.

Lemma indexr_unique: forall {A} {J : list A} {x T T'} 
  (a: indexr x J = Some T) (b: indexr x J = Some T'),
  T = T'.
Proof.
  intros. rewrite a in b. congruence.
Qed.


Lemma hk_unique: forall GV T K
  (a b: has_kind GV T K), a = b.
Proof.
  intros GV T K a.
  induction a; intros b; dependent destruction b.
  - eauto.
  - congruence.
  - congruence.
  - specialize (indexr_unique e e0). intros. subst. f_equal. eapply proof_irrelevance. 
  - specialize (IHa1 b1).
    specialize (IHa2 b2).
    subst. eauto.
  - specialize (hk_unique' _ _ _ a1 _ b1). intros. subst.
    specialize (IHa1 b1). specialize (IHa2 b2). congruence.
  - specialize (IHa b).
    subst. eauto.
  - specialize (hk_unique' _ _ _ a2 _ b2). intros. subst.
    specialize (IHa2 b2). subst.
    specialize (IHa1 b1). subst.
    eauto.
  - congruence.
  - congruence.
Qed.

(* ---------- Syntactic Weakening ----------------- *)

(*
  Given a context [TAll $1 $3, Top, Top], say that we weaken the context to [_, Top, T0, Top], so the _ type should be: TAll $2 $4, which is one splice 1 1
*)

Lemma indexr_splice1_map : forall i J' J T1 T,
  indexr i (J' ++ J) = Some T ->
  indexr (if i <? ‖ J ‖ then i else 1 + i) (map (splice (‖ J ‖) 1) (J' ++ T1 :: J)) = Some (splice (‖ J ‖) 1 T).
Proof.
  intros. rewrite <- indexr_splice1 with (y:=T1) in H. apply indexr_map with (f:= splice (‖J‖) 1) in H. auto.
Qed.

Lemma splice_splice : forall t a b, 
  splice a 1 (splice (b + a) 1 t) = splice (b + S (a)) 1 (splice (a) 1 t).
Proof.
  induction t; intros; simpl; intuition.
  - bdestruct (i <? b + a); intuition. 
    bdestruct (i <? a); intuition. bdestruct (i <? b + S a); intuition. bdestruct (i + 1 <? b + S a); intuition.
    bdestruct (i + 1 <? a); intuition. bdestruct (i <? a); intuition. bdestruct (i + 1 <? b + S a); intuition.
  - rewrite IHt1. rewrite IHt2. auto.
  - rewrite IHt1. rewrite IHt2. auto.
  - rewrite IHt. auto.
  - rewrite IHt1. rewrite IHt2. auto.
  - rewrite IHt. auto.
  - rewrite IHt. auto. 
Qed.

Lemma splice_splice' : forall a b, 
  (fun t => splice a 1 (splice (b + a) 1 t)) = (fun t => splice (b + S (a)) 1 (splice (a) 1 t)).
Proof.
  intros. apply functional_extensionality. intros. apply splice_splice.
Qed.


Lemma haskind_weaken: forall T J' J K K1,
    has_kind (J' ++ J) T K ->
    has_kind (J' ++ K1 :: J) (splice (length J) 1 T) K.
Proof.
  intros T. induction T; intros; inversion H; subst; simpl in *.
  - eapply k_bool.
  - eapply k_top.
  - eapply k_bot.
  - eapply k_var. replace (i+1) with (1+i). 2: lia.
    erewrite indexr_splice1. eauto.
  - eapply k_fun. eauto. eauto.
  - eapply k_all with (K1:=K0). eapply IHT1; auto. eapply IHT2 with (J':=K0::J'). eauto.
  - eapply k_tabs. eapply IHT with (J':=k::J'). eauto.
  - eapply k_tapp. eauto. eauto.
  - eapply k_dom. auto.
  - eapply k_range. auto.
Defined.


Lemma haskind_extend: forall T J K K1,
    has_kind J T K ->
    has_kind (K1 :: J) (splice (length J) 1 T) K.
Proof.
  intros. eapply haskind_weaken with (J':=[]). eauto.
Defined.

Fixpoint haskind_extend_mult J': forall T J K,
    has_kind J T K ->
    has_kind (J'++ J) (splice (length J) (length J') T) K.
Proof.
  destruct J'; intros; simpl in *.
  - rewrite splice_zero. eapply H.
  - eapply haskind_extend_mult in H. eapply haskind_extend in H.
    rewrite app_length in H. rewrite splice_acc' in H. eapply H.
Defined.

(* ============= Properties of Subtyping =========== *)

(* Properties of TopK *)

Lemma WfΔ_weaken JT JK (wf : WfΔ JT JK) : forall T K,
  has_kind JK T K ->
  WfΔ (T :+: JT) (K :: JK).
Proof.
  intros. unfold WfΔ in *. destruct wf as [wfL wf]. 
  split. simpl. rewrite map_length. congruence. 
  intros x T' Hidx.
  bdestruct (x =? ‖JK‖); subst.
  rewrite <- wfL in Hidx. unfold J_cons in Hidx. rewrite map_cons in Hidx. rewrite <- map_length with (f:=splice (‖JT‖) 1) in Hidx at 1. rewrite indexr_head in Hidx. rewrite indexr_head. exists K. split; auto. inversion Hidx; subst. rewrite wfL. apply haskind_extend. auto.
  unfold J_cons in Hidx. rewrite map_cons in Hidx. rewrite indexr_skip in Hidx. 2: rewrite map_length; lia. apply indexr_map'' in Hidx. destruct Hidx as [Tx [? ?]]. subst T'. destruct (wf x Tx H1) as [Kx [? ?]].
    rewrite indexr_skip; auto. exists Kx. split; auto. rewrite wfL. apply haskind_extend; auto.
Qed.


(* ---------- logical relation: selection paths and semantic kinds ---------- *)

(* A selection path records the pending projections (Dom or Range); without
   projection types every path is the root. *)
Inductive sel: Type :=
| sl_dom: sel 
| sl_range: sel 
.

Fixpoint pols (s : list sel) : bool :=
  match s with
    | nil => true
    | sl_range :: i => pols i
    | sl_dom :: i => negb (pols i)
  end.

Lemma pols_prepend : forall s i, pols (s ++ [i]) = pols (i :: s).
Proof.
  intros. induction s; simpl; auto.
  destruct a. rewrite IHs. destruct i; auto. rewrite IHs. destruct i; auto.
Qed.

Notation sl_root := [].

(* whenever we provide the value witness, we must also provide the selection path *)
Definition tpe := vl -> list sel -> Prop.

(*
  Only KTpe carries a selection path: a path selects from a value, and values
  live at KTpe (an arrow type always has kind KTpe).  At a higher kind the
  interpretation is a function between interpretations, with no path of its
  own.  The environment [env_kv] stores whole interpretations; a type
  variable denotes the one stored for it, which meets a value and a path only
  once it is used at kind KTpe.
*)
Fixpoint val_kind K :=
  match K with
  | KTpe => tpe
  | KArr K1 K2 => val_kind K1 -> val_kind K2
  end.

(* Semantic interpretation of equality *)
Fixpoint veq (K : kn) : (val_kind K) -> (val_kind K) -> Prop :=
  match K with
  | KTpe => 
      fun vt1 vt2 => forall v s, vt1 v s <-> vt2 v s
  | KArr K1 K2 => 
      fun vt1 vt2 => forall vt vt' (*: val_kind K1 *),
        veq K1 vt vt' -> 
        veq K2 (vt1 vt) (vt2 vt')
  end.

Lemma veq_eq_ext : forall K VT1 VT2,
  veq K VT1 VT2 <-> VT1 = VT2.
Proof.
  induction K. 
  - intros VT1 VT2. simpl. split. intro h. apply functional_extensionality. intro. apply functional_extensionality. intro. apply propositional_extensionality. auto. 
    intros; subst. split; auto.
  - intros VT1 VT2. split. simpl; intro. apply functional_extensionality. intro. 
    specialize (H x x). specialize (IHK1 x x). destruct IHK1. specialize (H1 eq_refl). specialize (H H1). specialize (IHK2 (VT1 x) (VT2 x)). apply IHK2; auto.
    intros; subst. simpl; intros. apply IHK2. specialize (IHK1 vt vt'). destruct IHK1. specialize (H0 H). congruence.
Qed.

Lemma veq_refl : forall K VT,
  veq K VT VT.
Proof.
  intros. apply veq_eq_ext. auto.
Qed.

Lemma veq_trans : forall K VT1 VT2 VT3,
  veq K VT1 VT2 -> veq K VT2 VT3 -> veq K VT1 VT3.
Proof.
  intros. apply veq_eq_ext in H. apply veq_eq_ext in H0. apply veq_eq_ext. congruence. 
Qed.

Lemma veq_symm : forall K VT1 VT2,
  veq K VT1 VT2 -> veq K VT2 VT1.
Proof.
  intros. apply veq_eq_ext in H. apply veq_eq_ext. congruence. 
Qed.

Lemma veq_congr :
  forall K1 K2 (F F' : val_kind (KArr K1 K2)) (A A' : val_kind K1),
    veq (KArr K1 K2) F F' ->
    veq (K1) A A' ->
    veq K2 (F A) (F' A').
Proof.
  intros. apply veq_eq_ext in H. apply veq_eq_ext in H0. apply veq_eq_ext. congruence.
Qed.

(* semantic interpretation of subtyping *)
(* at KTpe, vstp quantifies over paths, and the polarity of the path decides
   the direction of the inclusion *)

Fixpoint vstp (K : kn) : (val_kind K) -> (val_kind K) -> Prop :=
  match K with
  | KTpe => 
      fun vt1 vt2 => forall v s, if (pols s) 
                        then (vt1 v s) -> (vt2 v s) 
                        else (vt2 v s) -> (vt1 v s) 
  | KArr K1 K2 => 
      fun vt1 vt2 => forall vt (*: val_kind K1 *),
        vstp K2 (vt1 vt) (vt2 vt)
  end.

Lemma vstp_refl : forall K VT,
  vstp K VT VT.
Proof.
  induction K; intros. simpl; intros. destruct (pols s); intros; auto.
  simpl; intros. eauto.
Qed.

Lemma vstp_trans : forall K VT1 VT2 VT3,
  vstp K VT1 VT2 -> vstp K VT2 VT3 -> vstp K VT1 VT3.
Proof.
  intros. induction K.
  - simpl. intros. specialize (H v s). specialize (H0 v s). destruct (pols s); auto.
  - simpl. intros. eauto.
Qed.

Lemma veq_vstp : forall K VT1 VT2,
  veq K VT1 VT2 -> vstp K VT1 VT2.
Proof.
  intros. apply veq_eq_ext in H. subst. apply vstp_refl.
Qed.

Lemma vstp_veq_r : forall {K VT1 VT2'} VT2,
  vstp K VT1 VT2 ->
  veq K VT2 VT2' ->
  vstp K VT1 VT2'.
Proof.
  intros. apply vstp_trans with (VT2 := VT2); auto. apply veq_vstp; auto.
Qed. 

Lemma vstp_veq_l : forall {K VT1' VT2} VT1,
  vstp K VT1 VT2 ->
  veq K VT1 VT1' ->
  vstp K VT1' VT2.
Proof.
  intros. apply vstp_trans with (VT2 := VT1); auto. apply veq_vstp; auto. apply veq_symm; auto.
Qed.

(* ================== Semantic interpretation of typing ======================= *)

Definition likeFunctionType (VT: val_kind KTpe) :=
  forall v s,
    VT v s -> 
      forall vx,  
        VT vx (s ++ [sl_dom]) ->
        exists H ty, v = vabs H ty /\
        exists vy, tevaln (vx :: H) ty vy /\
          VT vy (s ++ [sl_range])
.


Fixpoint likeFunc (K : kn) : (val_kind K) -> Prop :=
  match K with
  | KTpe => 
      fun VT => likeFunctionType VT
  | KArr K1 K2 => 
      fun VT => forall vt1, likeFunc K1 vt1 ->
        likeFunc K2 (VT vt1)
  end.

Definition vt_none: tpe :=
  fun v s => False.


Definition vt_any: tpe :=
  (* Top holds every value at a positive path and none at a negative one, so
     Dom Top is empty; [vt_bot] is the dual. *)
  fun v s => pols s = true
.

Definition vt_bot: tpe :=
  fun v s => pols s = false.

(* At a non-root path, Bool (and likewise [vt_all]) behaves as Top: every
   value at a positive path, none at a negative one. *)
Definition vt_bool: tpe :=
  fun v s =>
    match s, v with
    | [], vbool v => True
    | [], _ => False
    | s, _ => pols s = true   (* as Top *)
    end.

Definition vt_fun (T1 T2: tpe): tpe :=
  fun v s =>
    match s, v with
    | [], vabs H ty  =>
        forall vx,
          T1 vx sl_root ->
          exists vy,
            tevaln (vx::H) ty vy /\
            T2 vy sl_root
    (* range and dom *)
    | sl_dom :: s', v  =>
        T1 v s'
    | sl_range :: s', v =>
        T2 v s'
    | _, _ => False
    end.

Definition vt_all K (TU : val_kind K) (TF : forall (VT1: val_kind K) (hlf: likeFunc K VT1) (h: vstp K VT1 TU), tpe ) : tpe :=
  fun v s =>
    match s, v with
    | [], vtabs H ty =>
        forall T1 h hlf,
          exists vy,
            tevaln H ty vy /\
            (TF T1 hlf h) vy sl_root
    | [], _ => False
    | s, _ => pols s = true (* as Top *)
    end.


Definition vt_dom TF : tpe :=
  fun v s =>
    TF v (sl_dom :: s)
.

Definition vt_range TF : tpe :=
  fun v s =>
    TF v (sl_range :: s)
.



(*
  val_kind depends only on the kind, and val_type only on a kinding derivation,
  which does not mention the bound context JT.  The type environment [env_kv]
  is therefore indexed by JK alone; bounds enter only through [env_dt] and [WfΔ].
*)
Definition env_kv JK :=
  forall x K, indexr x JK = Some K -> val_kind K.

Lemma envkv_nil:
  env_kv nil.
Proof.
  intros ???. inversion H.
Defined.

Lemma envkv_cons: forall J K,
    val_kind K ->
    env_kv J ->
    env_kv (K::J).
Proof.
  intros. intros ???.
  destruct (Nat.eq_dec x (length J)). subst.
  rewrite indexr_head in H. inversion H. subst. eauto.
  rewrite indexr_skip in H. eapply X0. eauto. eauto.
Defined.




Require Import Coq.Arith.Compare_dec.

Lemma indexr_hit: forall {T} J' J (K:T) ,
    indexr (length J) (J' ++ K :: J) = Some K.
Proof.
  intros. rewrite indexr_skips. rewrite indexr_head. eauto. simpl. eauto.
Qed.

Lemma envkv_weaken: forall J' J K,
    val_kind K ->
    env_kv (J'++J) ->
    env_kv (J'++K::J).
Proof.
  intros. intros ???.
  destruct (Nat.eq_dec x (length J)). subst.
  rewrite indexr_hit in H. inversion H. subst. eauto.
  rewrite indexr_splice2 in H; eauto.
Defined.


Fixpoint val_type {JK T K} (h : has_kind JK T K) (W : env_kv JK) {struct h}: val_kind K :=
  match h, T, K return val_kind K with
  | k_bool _, _, _  =>
      vt_bool
  | k_var _ x K IX, _, _ =>
      W x K IX
  | k_fun _ T1 T2 h1 h2, _, _ =>
      vt_fun (val_type h1 W) (val_type h2 W)
  | k_all _ T1 T2 K1 h1 h, _, _ =>
    (* an argument interpretation must meet the invariants [env_type] imposes
       on every stored one: functionality (hlf) and the bound (wff) *)
      vt_all (K1) (val_type h1 W) (fun VT1 hlf wff => val_type h (envkv_cons _ _ VT1 W))
  | k_tabs _ K1 T2 K2 h, _, _ =>
      (fun VT1 => val_type h (envkv_cons _ _ VT1 W))
  | k_tapp _ TF TX K1 K2 hf hx, _, _ =>
      val_type hf W (val_type hx W)
  | k_top _, _, _ =>
      vt_any
  | k_bot _, _, _ =>
      vt_bot
  | k_dom _ T h, _, _ =>
      vt_dom (val_type h W) 
  | k_range _ T h, _, _ =>
      vt_range (val_type h W)
  end.




Definition likeFunctionType1 (VT : tpe) :=
    forall v s,
      vt_fun (vt_dom VT) (vt_range VT) v s -> VT v s.


(* subtyping context interpretation *)
Definition env_dt JT JK (WFJ : env_kv JK) :=
  forall x T K (ht: indexr x JT = Some T) (hidx: indexr x JK = Some K) (hk: has_kind JK T K),
    vstp K (WFJ x K hidx) (val_type hk WFJ)
.

(* functionality interpretation *)
Definition env_func JK (WFJ : env_kv JK) :=
  forall x K (hidx : indexr x JK = Some K), (* likeFunc constrains the KTpe leaves *)
    likeFunc K (WFJ x K hidx)
. 


Definition exp_type H J (h2: env_kv J) t T :=
  exists v (h1: has_kind J T KTpe),
    tevaln H t v /\
    val_type h1 h2 v sl_root.

(*
  The environment interpretation: H matches G, and every stored interpretation
  is functional ([env_func]) and below its bound ([env_dt]).  Bounds are
  related by [vstp] rather than by implication, since a bound may have a
  higher kind.
*)
Definition env_type (H: venv) (G: tenv) (JT:ktenv) (JK: kkenv) (h2: env_kv JK):=
  length H = length G /\
  env_func JK h2 /\
  env_dt JT JK h2 /\  (* the subtyping context, semantic bound *)
  forall x T,
    indexr x G = Some T ->
    exists v (h1: has_kind JK T KTpe),
      indexr x H = Some v /\
      val_type h1 h2 v sl_root.

(*
  WfΔ is in Set, so it cannot be a conjunct of a Prop; sem_type takes it as an
  argument instead.
*)
Definition sem_type G JT JK t T :=
  forall H (h2: env_kv JK) (hd: WfΔ JT JK) (* well-formed contexts *),
    env_type H G JT JK h2 ->
    exp_type H JK h2 t T.




(* ---------- LR helper lemmas  ---------- *)

(* weakening *)


Lemma aux0: forall i i' J K
  (eq: i = i')
  (h2: forall i K, indexr i (J) = Some K -> val_kind K)
  (h2A: indexr i (J) = Some K -> val_kind K)
  (h2B: indexr i' (J) = Some K -> val_kind K)
  (eq2A: h2A = h2 i K)
  (eq2B: h2B = h2 i' K)
  eA eB,
    h2A eA = h2B eB.
Proof.
  intros. subst i'. subst. (* note: subst i' works, but not rewrite *)
  replace eA with eB. eauto. eapply proof_irrelevance.
Qed.

Lemma envkv_cons_head: forall J K1 vk h2 IX,
    envkv_cons J K1 vk h2 (length J) K1 IX = vk.
Proof.
  intros J K1 vk h2 IX.
  unfold envkv_cons.
  destruct (Nat.eq_dec (length J) (length J)) as [Heq | Hneq].
  - dependent destruction Heq.
    remember indexr_head. replace IX with e. 2: eapply proof_irrelevance.
    cbn.
    remember (eq_ind (if length J =? length J then Some K1 else indexr (length J) J)
      (fun o : option kn => o = Some K1) e (Some K1) e).
    simpl in e0.
    dependent destruction e0.
    cbn. eauto.
  - congruence.
Qed.

Lemma envkv_cons_skip: forall J K1 K i vk (h2:env_kv J) IX IX',
    i < length J ->
    envkv_cons J K1 vk h2 i K IX' = h2 i K IX.
Proof.
  intros.
  unfold envkv_cons.
  destruct (Nat.eq_dec i (length J)) as [Heq | Hneq].
  - lia.
  - eapply aux0. eauto. eauto. eauto.
Qed.


Lemma envkv_weaken_hit: forall J' J K1 vk h2 IX,
    envkv_weaken J' J K1 vk h2 (length J) K1 IX = vk.
Proof.
  intros.
  unfold envkv_weaken.
  destruct (Nat.eq_dec (length J) (length J)) as [Heq | Hneq].
  - dependent destruction Heq.
    remember (indexr_hit J' J K1). replace IX with e. 2: eapply proof_irrelevance.
    cbn.
    remember (eq_ind (indexr (length J) (J' ++ K1 :: J))
      (fun o : option kn => o = Some K1) e (Some K1) e).
    simpl in e0.
    dependent destruction e0.
    cbn. eauto.
  - congruence.
Qed.


Lemma envkv_weaken_lt: forall J' J K1 K i vk h2 IX IX',
    i < length J ->
    envkv_weaken J' J K1 vk h2 i K IX' = h2 i K IX.
Proof.
  intros.
  unfold envkv_weaken.
  destruct (Nat.eq_dec i (length J)) as [Heq | Hneq].
  - lia.
  - eapply aux0. bdestruct (i <? length J). eauto. lia. eauto. eauto.
Qed.

Lemma envkv_weaken_ge: forall J' J K1 K i i' vk h2 IX IX',
    i >= length J ->
    i' = i+1 ->
    envkv_weaken J' J K1 vk h2 i' K IX' = h2 i K IX.
Proof.
  intros.
  unfold envkv_weaken.
  destruct (Nat.eq_dec i' (length J)) as [Heq | Hneq].
  - lia.
  - eapply aux0. bdestruct (i' <? length J). lia. lia. eauto. eauto.
Qed.


Lemma aux1: forall J' J (h2 : env_kv (J' ++ J)) i K e K1 vk e1,
    h2 i K e = (envkv_weaken J' J K1 vk h2) (if i <? length J then i else i+1) K e1.
Proof.
  intros.
  bdestruct (i <? length J).
  - unfold envkv_weaken.
    remember (Nat.eq_dec i (length J)). destruct s. lia.
    remember (h2 i K) as h2A.
    remember (h2 (if i <? length J then i else i - 1) K) as h2B.
    unfold eq_ind.
    remember (indexr_splice2 J' J i K1 n) as IS.
    assert ((if i <? length J then i else i - 1) = i) as RW. bdestruct (i <? length J); lia.

    (* h2A and h2B have different types, since their indices agree only up to
       RW, so their equality can be neither stated nor obtained by rewriting;
       [aux0] closes the goal instead, by substitution and proof irrelevance. *)

    eapply aux0. eauto. eauto. eauto.

  - unfold envkv_weaken.
    remember (Nat.eq_dec (i+1) (length J)). destruct s. lia.
    remember (h2 i K) as h2A.
    remember (h2 (if i + 1 <? length J then i + 1 else i + 1 - 1) K) as h2B.
    unfold eq_ind.
    remember (indexr_splice2 J' J (i + 1) K1 n) as IS.
    assert ((if i+1 <? length J then i+1 else i+1-1) = i) as RW. bdestruct (i+1 <? length J); lia.
    eapply aux0. eauto. eauto. eauto.
Qed.

Lemma aux2: forall J' J K1 k vk h2 VT1,
    (envkv_cons (J' ++ K1 :: J) k VT1 (envkv_weaken J' J K1 vk h2)) =
      (envkv_weaken (k :: J') J K1 vk (envkv_cons (J' ++ J) k VT1 h2)).
Proof.
  intros.
  eapply functional_extensionality_dep. intros i.
  eapply functional_extensionality_dep. intros K.
  eapply functional_extensionality_dep. intros IX.
  assert (indexr i (k :: J' ++ K1 :: J) = Some K) as IX'. eapply IX.
  bdestruct (i =? length J).
  - remember (envkv_weaken J' J K1 vk h2).
    remember (envkv_cons (J' ++ J) k VT1 h2).
    assert (K = K1). subst i. replace (k :: J' ++ K1 :: J) with ((k :: J') ++ K1 :: J) in IX'.
    rewrite indexr_hit in IX'. inversion IX'. eauto. eauto.
    subst i K. erewrite envkv_weaken_hit. erewrite envkv_cons_skip.
    2: { rewrite app_length. simpl. lia. }
    Unshelve. 2: rewrite indexr_hit; eauto.
    subst e.
    erewrite envkv_weaken_hit. eauto.
  - bdestruct (i <? length J).
    erewrite envkv_cons_skip. erewrite envkv_weaken_lt.
    erewrite envkv_weaken_lt. erewrite envkv_cons_skip.
    eauto.
    rewrite app_length. lia. eauto. eauto. rewrite app_length. simpl. lia.
    assert (i > length J). lia.
    assert (i-1 >= length J). lia.
    assert (i = i-1+1). lia.
    bdestruct (i =? length (J'++K1::J)).
    + subst i.
      assert (K = k). rewrite indexr_head in IX'. inversion IX'. eauto.
      subst K.
      erewrite envkv_cons_head. erewrite envkv_weaken_ge. erewrite envkv_cons_head. eauto.
      rewrite app_length. lia. rewrite app_length, app_length. simpl. lia.
    + erewrite envkv_weaken_ge. 3: eauto. 2: lia.
      erewrite envkv_cons_skip. 2: { eapply indexr_var_some' in IX'. simpl in *. rewrite app_length in *. simpl in *. lia. }
      erewrite envkv_weaken_ge. 3: eauto. 2: lia.
      erewrite envkv_cons_skip. eauto. eapply indexr_var_some' in IX'. simpl in *. rewrite app_length in *. simpl in *. lia.
      Unshelve.
      rewrite indexr_skip in IX'. eauto.
      rewrite app_length. simpl. lia.
      rewrite indexr_skips. rewrite indexr_skip, indexr_skips, indexr_skip in IX'; eauto.
      simpl. eauto. rewrite app_length. simpl. lia. eauto.
      rewrite indexr_skips. rewrite indexr_skip, indexr_skips, indexr_skip in IX'; eauto.
      simpl. eauto. rewrite app_length. simpl. lia. eauto.
      replace (((k :: J') ++ J)) with (k::J'++J). rewrite indexr_head in *. eauto. eauto.
      eapply indexr_var_some' in IX'. rewrite indexr_skips'.
      replace (k :: J' ++ K1 :: J) with ((k::J') ++ (K1::J)) in IX.
      rewrite indexr_skips' in IX. replace (i - length (K1::J)) with (i-1-length J) in IX. eauto.
      simpl. lia. simpl. lia. eauto. eauto.
      rewrite indexr_skip in IX'. eauto. eauto.
      rewrite indexr_skip in IX'. rewrite indexr_skips' in IX'. rewrite indexr_skips'.
      replace (i - length (K1::J)) with (i-1-length J) in IX'. eauto.
      simpl. lia. eauto. simpl. eauto. eauto.
Qed.

Lemma envkv_weaken_eq_extend: forall J K1 vk h2,
    envkv_weaken [] J K1 vk h2 = envkv_cons J K1 vk h2.
Proof.
  intros.
  eapply functional_extensionality_dep. intros i.
  eapply functional_extensionality_dep. intros K.
  eapply functional_extensionality_dep. intros IX.
  simpl in *.
  assert ((if i =? length J then Some K1 else indexr i J) = Some K). eapply IX.
  bdestruct (i =? length J).
  - inversion H. subst.
    rewrite envkv_cons_head, envkv_weaken_hit. eauto.
  - eapply indexr_var_some' in H as LT.
    erewrite envkv_cons_skip, envkv_weaken_lt; eauto.
    Unshelve. simpl. eauto.
Qed.


Lemma fun2_extensionality_transport
  {A : Type}
  {F F' : A -> Type}
  (Heq : forall a, F a = F' a)
  {T : A -> Type}
  (t1 : forall a, F a -> T a)
  (t2 : forall a, F' a -> T a)
  (Hbody :
     forall a (f : F a),
       t1 a f =
       t2 a (eq_rect _ (fun X => X) f _ (Heq a))) :
  (fun a f => t1 a f)
  =
  (fun a f => t2 a
      (eq_rect _ (fun X => X) f _ (Heq a))).
Proof.
  eapply functional_extensionality_dep; intro a.
  apply functional_extensionality_dep; intro f.
  apply Hbody.
Qed.



(* =================== LR Lemmas ==================== *)

Lemma env_func_weaken : forall JK W K (VT : val_kind K), 
  env_func JK W ->
  likeFunc K VT ->
  env_func (K :: JK) (envkv_cons JK K VT W)
.
Proof.
  intros. unfold env_func in *. intros. bdestruct (x =? ‖JK‖).
  subst. pose hidx as hidx'. rewrite indexr_head in hidx'. inversion hidx'; subst. rewrite envkv_cons_head. auto.
  erewrite envkv_cons_skip. eapply H. eauto. apply indexr_var_some' in hidx. simpl in hidx; lia. Unshelve. rewrite indexr_skip in hidx; auto.
Qed.


Lemma valt_functionality : forall {T K JK} (W : env_kv JK), 
  env_func JK W ->
  forall (hk : has_kind JK T K),
    likeFunc K (val_type hk W).
Proof.
  induction T; intros.
  - dependent destruction hk; simpl. unfold likeFunctionType. intros.
    destruct s; simpl in *. inversion H1.
    destruct s; simpl in *. rewrite pols_prepend in H1. simpl in H1. rewrite H0 in H1. simpl in H1. inversion H1.
      rewrite pols_prepend in H1. simpl in H1. rewrite H0 in H1. simpl in H1. inversion H1.
  - dependent destruction hk; simpl. unfold likeFunctionType. intros. unfold vt_any in H0, H1. rewrite pols_prepend in H1.
    simpl in H1. rewrite H0 in H1; discriminate H1.
  - dependent destruction hk; simpl. unfold likeFunctionType. intros. unfold vt_bot in H0, H1. rewrite pols_prepend in H1.
    simpl in H1. rewrite H0 in H1; discriminate H1. 
  - dependent destruction hk; simpl. specialize (H i K e). auto. 
  - dependent destruction hk. intros v s. specialize (IHT1 KTpe JK W H hk1). specialize (IHT2 KTpe JK W H hk2). 
    destruct s.
    + intros. destruct v; simpl in H0; try contradiction. rewrite app_nil_l in H1. exists l, t. split; auto. 
    + simpl in *. destruct s; simpl; intros. eapply IHT1; auto. eapply IHT2; auto.
  - dependent destruction hk. simpl. unfold likeFunctionType. simpl; intros. destruct s. 
    rewrite app_nil_l in H1. simpl in H1. inversion H1.
    simpl in H1. rewrite pols_prepend in H1. simpl in H1. simpl in H0. 
    destruct s. rewrite H0 in H1; inversion H1. rewrite H0 in H1; inversion H1.
  - dependent destruction hk. intros VT1. simpl. intros.  eapply IHT. eapply env_func_weaken; auto.
  - dependent destruction hk. simpl. specialize (IHT1 (KArr K1 K2) JK W H hk1). eapply IHT1; simpl. eapply IHT2; auto.
  - dependent destruction hk. simpl. unfold vt_dom. specialize (IHT KTpe JK W H hk). simpl in IHT. unfold likeFunctionType in *; intros.  
    specialize (IHT v (sl_dom :: s) H0 vx H1). auto.
  - dependent destruction hk. simpl. unfold vt_range. specialize (IHT KTpe JK W H hk). simpl in IHT. unfold likeFunctionType in *; intros.
    specialize (IHT v (sl_range :: s) H0 vx H1). auto.
Qed.



Lemma valt_weaken: forall T J' J K1 K vk (h1: has_kind (J'++J) T K) h2,
    val_type h1 h2 =
    val_type (haskind_weaken T J' J K K1 h1)
    (envkv_weaken J' J K1 vk h2).
Proof.
  intros T. induction T; intros; inversion h1; subst.
  - dependent destruction h1.
    simpl. split; eauto.
  - dependent destruction h1. simpl. auto.
  - dependent destruction h1. simpl. auto.
  - dependent destruction h1.
    remember (k_var (J'++J) i K e) as hx1.
    remember ((haskind_weaken (TVar i) J' J K K1 hx1)) as hx1'.
    remember ((envkv_weaken J' J K1 vk h2)) as h2'.
    dependent destruction hx1. inversion Heqhx1. rewrite Heqhx1 in *.
    dependent destruction hx1'.
    simpl.
    subst h2'. eapply aux1.
  - (* TFun *)
    dependent destruction h1.
    simpl in *.
    assert (val_type h1_1 h2 = val_type (haskind_weaken T1 J' J KTpe K1 h1_1) (envkv_weaken J' J K1 vk h2)). eapply IHT1.
    assert (val_type h1_2 h2 = val_type (haskind_weaken T2 J' J KTpe K1 h1_2) (envkv_weaken J' J K1 vk h2)). eapply IHT2.
    rewrite H, H0. eauto.
  - (* TAll *)
    dependent destruction h1. simpl.
    specialize (hk_unique' _ _ _ h1_1 _ H1). intros. subst.
    specialize (hk_unique _ _ _ h1_2 H3). specialize (hk_unique _ _ _ h1_1 H1). intros; subst.
    rewrite IHT1 with (K1 := K1) (vk := vk). f_equal.
    apply functional_extensionality_dep. intros VT1. 
    apply functional_extensionality. intros hlf.
    apply functional_extensionality. intros. 
    {
      specialize IHT2 with (J':=K2::J') (J:=J) (vk:=vk) (h1:=H3) (h2:=(envkv_cons (J'++J) K2 VT1 h2)).
      rewrite aux2.
      eapply IHT2.
    }
  - (* TTAbs *)
    dependent destruction h1.
    remember (k_tabs (J' ++ J) k T K2 h1) as h1'.
    dependent destruction h1'.
    simpl in *. eapply functional_extensionality.
    intros.
    specialize IHT with (J':=k::J') (h1:=h1') (h2:=(envkv_cons (J' ++ J) k x h2)) (vk:=vk).
    rewrite aux2. eapply IHT.
  - (* TTApp *)
    dependent destruction h1. simpl.
    specialize (IHT1) with (h1:=h1_1) (h2:=h2).
    erewrite IHT1.
    specialize (IHT2) with (h1:=h1_2) (h2:=h2).
    erewrite IHT2.
    eauto.
  - (* TDom *) 
    dependent destruction h1. simpl. erewrite IHT; eauto.
  - (* TRange *)
    dependent destruction h1. simpl. erewrite IHT; eauto.
Qed.


Lemma valt_extend: forall T J K1 vk (h1: has_kind J T KTpe) h2 v2 s2,
    val_type h1 h2 v2 s2 <->
    val_type (haskind_extend T J KTpe K1 h1)
    (envkv_cons J K1 vk h2) v2 s2.
Proof.
  intros.
  specialize valt_weaken with (J':=[]). simpl. intros. unfold haskind_extend.
  replace (envkv_cons J K1 vk h2) with (envkv_weaken [] J K1 vk h2).
  erewrite H. 2: eapply envkv_weaken_eq_extend. split; eauto.
Qed.


(* substitution *)

Lemma xxx4: forall J T1 K1 K2,
  has_kind J T1 K1 ->
  K1 = K2 ->
  has_kind J T1 K2.
Proof.
  intros.
  congruence.
Defined.


Lemma xxx3: forall (J' J: kkenv) K1 K2 i,
  i = length J ->
  indexr i (J' ++ K1 :: J) = Some K2 ->
  K1 = K2.
Proof.
  intros. subst i.
  erewrite indexr_skips in H0.
  erewrite indexr_head in H0.
  congruence.
  simpl. eauto.
Defined.


Fixpoint hask_subst T2: forall J' J T1 K1 K2,
    has_kind (J' ++ K1 :: J) T2 K2 ->
    has_kind J T1 K1 ->
    has_kind (J'++J) (subst T2 (length J) (splice (length J) (length J') T1)) K2.
Proof.
  destruct T2; intros; inversion H; subst; simpl in *.
  - eapply k_bool.
  - eapply k_top.
  - eapply k_bot.
  - destruct (Nat.eq_dec i (length J)) as [Heq | Hneq].
    + eapply haskind_extend_mult. eapply xxx4. eauto. eapply xxx3; eauto.
    + eapply k_var.
      rewrite indexr_splice2 in H2. eapply H2. eauto.
  - eapply k_fun. eauto. eauto.
  - eapply k_all. eauto. rewrite splice_acc. 
    eapply hask_subst with (J':=K0::J'). eauto. eauto.
  - eapply k_tabs. rewrite splice_acc.
    eapply hask_subst with (J':=k::J'). eauto. eauto.
  - eapply k_tapp. eauto. eauto.
  - eapply k_dom. eauto.
  - eapply k_range. eauto.
Defined.

Lemma hask_subst1: forall J T2 T1 K1,
    has_kind (K1 :: J) T2 KTpe ->
    has_kind J T1 K1 ->
    has_kind J (subst T2 (length J) T1) KTpe.
Proof.
  intros. eapply hask_subst with (J':=[]) in H0.
  simpl in H0. rewrite splice_zero in H0. eauto.
  simpl. eauto.
Defined.

Lemma hask_subst1': forall J T2 T1 K1 K,
    has_kind (K1 :: J) T2 K ->
    has_kind J T1 K1 ->
    has_kind J (subst T2 (length J) T1) K.
Proof.
  intros. apply hask_subst with (J':=[]) (T2:=T2) (K2:=K) in H0; auto.
  simpl in H0. rewrite splice_zero in H0; auto.
Defined.


Lemma aux1b: forall J' J K1 T1K WFJ i e0 e1 vy,
    i <> length J ->
    (envkv_weaken J' J K1 T1K WFJ) i KTpe e0 vy = WFJ (if i <? length J then i else i - 1) KTpe e1 vy.
Proof.
  intros.
  bdestruct (i <? length J).
  erewrite envkv_weaken_lt. eauto. eauto.
  erewrite envkv_weaken_ge. eauto. lia. lia.
Qed.

Lemma aux1b': forall J' J K1 T1K WFJ i e0 e1,
    i <> length J ->
    (envkv_weaken J' J K1 T1K WFJ) i KTpe e0 = WFJ (if i <? length J then i else i - 1) KTpe e1.
Proof.
  intros.
  bdestruct (i <? length J).
  erewrite envkv_weaken_lt. eauto. eauto.
  erewrite envkv_weaken_ge. eauto. lia. lia.
Qed.

Lemma aux1b'': forall J' J K1 K T1K WFJ i e0 e1,
    i <> length J ->
    (envkv_weaken J' J K1 T1K WFJ) i K e0 = WFJ (if i <? length J then i else i - 1) K e1.
Proof.
  intros.
  bdestruct (i <? length J).
  erewrite envkv_weaken_lt. eauto. eauto.
  erewrite envkv_weaken_ge. eauto. lia. lia.
Qed.

Lemma valt_extend': forall T J K1 K vk (h1: has_kind J T K) h2,
    val_type h1 h2 =
    val_type (haskind_extend T J K K1 h1)
    (envkv_cons J K1 vk h2).
Proof.
  intros.
  specialize valt_weaken with (J':=[]). simpl. intros. unfold haskind_extend.
  replace (envkv_cons J K1 vk h2) with (envkv_weaken [] J K1 vk h2).
  erewrite H. 2: eapply envkv_weaken_eq_extend. split; eauto.
Qed.

Lemma valt_extend'': forall T J K1 K vk (h1: has_kind J T K) (h' : has_kind (K1 ::J) (splice (‖J‖) 1 T) K) h2,
    val_type h1 h2 =
    val_type h'
    (envkv_cons J K1 vk h2).
Proof.
  intros. pose ((haskind_extend T J K K1 h1)) as hk. specialize (hk_unique _ _ _ hk h'). intros; subst. apply valt_extend'.
Qed.


Lemma valt_subst: forall T2 J' J K1 K2 T1K WFJ T1 (h1f : has_kind (J'++K1 :: J) T2 K2) HK1,
    T1K = val_type (haskind_extend_mult J' T1 J K1 HK1) WFJ ->
    val_type h1f (envkv_weaken J' J K1 T1K WFJ) =
    val_type (hask_subst T2 J' J T1 K1 K2 h1f HK1) WFJ.
Proof.
  intros T2. induction T2; intros; inversion h1f.
  - dependent destruction h1f.
    simpl. eauto.
  - dependent destruction h1f. simpl. auto.
  - dependent destruction h1f. simpl. auto. 
  - dependent destruction h1f.
    remember (k_var (J' ++ K1 :: J) i K e) as hx1.
    remember (hask_subst (TVar i) J' J T1 K1 K hx1 HK1) as hx1'.
    remember (envkv_weaken J' J K1 T1K WFJ) as h2'.
    dependent destruction hx1. simpl.

    simpl in *. remember (Nat.eq_dec i (length J)).
    destruct s.
    + subst i.
      simpl in *.
      assert (K1 = K). eapply xxx3; eauto.
      subst K1.
      remember (haskind_extend_mult J' T1 J K).
      remember (xxx3 J' J K K x e1).
      remember (xxx4 J T1 K K HK1).
      compute in Heqhx1'.
      assert (h0 (e2 e0) = HK1). {
        subst h0. compute. remember (e2 e0).
        dependent destruction e3. eauto.
      }
      rewrite H0 in Heqhx1'. subst h2' h hx1'.
      subst x. rewrite envkv_weaken_hit.
      subst T1K. eauto.

    + dependent destruction hx1'.
      simpl. subst h2'. eapply aux1b''. eauto.

  - (*TFun*) dependent destruction h1f. simpl.
    assert (H21: val_type h1f1 (envkv_weaken J' J K1 T1K WFJ) = val_type (hask_subst T2_1 J' J T1 K1 KTpe h1f1 HK1) WFJ). apply IHT2_1. auto. rewrite H21.
    assert (H22: val_type h1f2 (envkv_weaken J' J K1 T1K WFJ) = val_type (hask_subst T2_2 J' J T1 K1 KTpe h1f2 HK1) WFJ). apply IHT2_2. auto. rewrite H22. auto.
  - (*TAll*) 
    dependent destruction h1f. simpl.
    specialize (hk_unique' _ _ _ H2 _ h1f1). intros; subst K2. specialize (hk_unique _ _ _ h1f1 H2). specialize (hk_unique _ _ _ h1f2 H4). intros; subst h1f2 h1f1.
    rewrite IHT2_1 with (T1:=T1) (HK1:=HK1); auto. f_equal; auto.
    apply functional_extensionality_dep. intros VT1.
    apply functional_extensionality. intros hlf. 
    apply functional_extensionality. intros. 
    assert (HVT: forall VT1, val_type (haskind_extend_mult (K0 :: J') T1 J K1 HK1) (envkv_cons (J' ++ J) K0 VT1 WFJ) = val_type (haskind_extend_mult J' T1 J K1 HK1) WFJ). { intros.
      simpl. elim_eq_rect. simpl. elim_eq_rect. simpl.
      rewrite <- valt_extend'. reflexivity.
    }    
    {
      rewrite splice_acc. rewrite aux2.
      specialize (IHT2_2 (K0 :: J') J K1 KTpe T1K (envkv_cons (J' ++ J) K0 VT1 WFJ) T1 H4 HK1).
      specialize (HVT VT1). rewrite <- HVT in H.
      specialize (IHT2_2 H). auto.
    }
  - (*TTAbs*) dependent destruction h1f. remember (k_tabs (J' ++ K1 :: J) k T2 K2 h1f) as h1f'.
    dependent destruction h1f'. simpl. rewrite splice_acc.
    apply functional_extensionality. intro vk.
    rewrite aux2.
    assert (HT1K: val_type (haskind_extend_mult (k :: J') T1 J K1 HK1) (envkv_cons (J' ++ J) k vk WFJ) = val_type (haskind_extend_mult J' T1 J K1 HK1) WFJ). { intros.
      simpl. elim_eq_rect. simpl. elim_eq_rect. simpl.
      rewrite <- valt_extend'. reflexivity.
    } rewrite <- HT1K in H.
    specialize (IHT2 (k :: J')) with (h1f := h1f') (WFJ := (envkv_cons (J' ++ J) k vk WFJ)) (T1K := T1K). specialize (IHT2 T1 HK1 H).
    replace (val_type h1f' (envkv_weaken (k :: J') J K1 T1K (envkv_cons (J' ++ J) k vk WFJ))) with (val_type (hask_subst T2 (k :: J') J T1 K1 K2 h1f' HK1) (envkv_cons (J' ++ J) k vk WFJ)). (*using IHT2*)
    auto.
  - (*TTApp*) dependent destruction h1f. simpl.
    specialize (IHT2_2) with (h1f := h1f2). specialize (IHT2_2 T1K WFJ T1 HK1 H). rewrite IHT2_2.
    remember ((val_type (hask_subst T2_2 J' J T1 K1 K0 h1f2 HK1) WFJ)) as VT2.
    specialize (IHT2_1) with (h1f := h1f1). specialize (IHT2_1 T1K WFJ T1 HK1 H). rewrite IHT2_1. auto.
  - (*TDom*) dependent destruction h1f. simpl. 
    specialize (IHT2 J' J K1 KTpe T1K WFJ T1 h1f HK1). rewrite IHT2; auto.
  - (*TRange*) dependent destruction h1f. simpl.
    specialize (IHT2 J' J K1 KTpe T1K WFJ T1 h1f HK1). rewrite IHT2; auto.
Qed.


Lemma valt_subst1: forall T2 J K1 T1K WFJ T1 (h1f : has_kind (K1 :: J) T2 KTpe) HK1 vy,
  T1K = val_type HK1 WFJ ->
  val_type h1f (envkv_cons J K1 T1K WFJ) vy =
  val_type (hask_subst1 J T2 T1 K1 h1f HK1) WFJ vy.
Proof.
  intros.
  specialize valt_subst with (J':=[]). simpl. intros. unfold hask_subst1.
  unfold eq_rect. remember (splice_zero T1 (length J)).
  clear Heqe.
  dependent destruction e.
  replace (envkv_cons J K1 T1K WFJ) with (envkv_weaken [] J K1 T1K WFJ).
  erewrite H0 with (T1:=T1) (HK1:=HK1). eauto. 2: eapply envkv_weaken_eq_extend.
  unfold eq_rec_r, eq_rec, eq_rect.
  remember (eq_sym (splice_zero T1 (length J))). clear Heqe. dependent destruction e.
  eauto.
Qed.

Lemma valt_subst1': forall T2 J K K1 T1K WFJ T1 (h1f : has_kind (K1 :: J) T2 K) HK1 ,
  T1K = val_type HK1 WFJ ->
  val_type h1f (envkv_cons J K1 T1K WFJ) =
  val_type (hask_subst1' J T2 T1 K1 K h1f HK1) WFJ .
Proof.
  intros.
  specialize valt_subst with (J':=[]). simpl. intros. unfold hask_subst1'.
  unfold eq_rect. remember (splice_zero T1 (length J)).
  clear Heqe.
  dependent destruction e.
  replace (envkv_cons J K1 T1K WFJ) with (envkv_weaken [] J K1 T1K WFJ).
  erewrite H0 with (T1:=T1) (HK1:=HK1). eauto. 2: eapply envkv_weaken_eq_extend.
  unfold eq_rec_r, eq_rec, eq_rect.
  remember (eq_sym (splice_zero T1 (length J))). clear Heqe. dependent destruction e.
  eauto.
Qed.



(* ---------- env extension lemmas  ---------- *)

Lemma envdt_empty : forall W,
  env_dt [] [] W.
Proof.
  intros. unfold env_dt; intros. inversion ht.
Qed.

Lemma envfc_empty : forall W,
  env_func [] W.
Proof.
  intros. unfold env_func; intros. inversion hidx.
Qed.

Lemma envt_empty: forall W,
    env_type [] [] [] [] W.
Proof.
  intros. split. eauto. split. apply envfc_empty. split. apply envdt_empty. intros. inversion H.
Qed.

Lemma envt_extend: forall E G JT JK h2 v1 T1 (h1: has_kind JK T1 KTpe),
    env_type E G JT JK h2 ->
    val_type h1 h2 v1 sl_root ->
    env_type (v1::E) (T1::G) JT JK h2.
Proof.
  intros.
  remember H as WFE. clear HeqWFE.
  destruct H as (? & Wfft & Wfdt & ?). split. simpl. eauto.
  split. auto. split; auto.
  intros x T IX. bdestruct (x =? length G).
  - subst x. rewrite indexr_head in IX. inversion IX. subst T1.
    exists v1. rewrite <- H. rewrite indexr_head. eauto.
  - rewrite indexr_skip in IX; eauto.
    eapply WFE in IX as IX. destruct IX as (v2 & ? & ?).
    exists v2. rewrite indexr_skip; eauto. lia.
Qed.

Lemma envfc_extend : forall JK K VT W,
  env_func JK W ->
  likeFunc K VT ->
  env_func (K :: JK) (envkv_cons JK K VT W).
Proof.
  intros. unfold env_func; intros. bdestruct (x =? ‖JK‖).
  subst. pose hidx as hidx'. rewrite indexr_head in hidx'. inversion hidx'.
  subst. erewrite envkv_cons_head. auto.
  erewrite envkv_cons_skip; eauto. apply indexr_var_some' in hidx; simpl in hidx; lia. Unshelve. rewrite indexr_skip in hidx; auto.
Qed.

Lemma envdt_extend : forall JT JK U K1 (vk : val_kind K1) (hk : has_kind JK U K1) WFJ,
  env_dt JT JK WFJ ->
  WfΔ JT JK ->
  vstp K1 vk (val_type hk WFJ) ->
  env_dt (U :+: JT) (K1 :: JK) (envkv_cons JK K1 vk WFJ).
Proof.
  intros. unfold env_dt. intros. 
  bdestruct (x =? ‖JK‖); subst.
  - pose hidx as hidx'. rewrite indexr_head in hidx'. inversion hidx'; subst. clear hidx'. rewrite envkv_cons_head.
    unfold J_cons in ht. rewrite map_cons in ht. destruct H0 as [HL ?]. rewrite <- HL in ht. rewrite <- map_length with (f := splice (‖JT‖) 1) in ht at 1. rewrite indexr_head in ht. rewrite HL in ht. inversion ht; subst; clear ht.
    specialize (valt_extend' U JK K K vk hk WFJ). intros. remember ((haskind_extend U JK K K hk)) as hext. specialize (hk_unique _ _ _ hext hk0). intros; subst.
    congruence.
  - unfold J_cons in ht. rewrite map_cons in ht. destruct H0 as [HL ?]. rewrite HL in ht. rewrite indexr_skip in ht. 2: rewrite map_length; congruence.
    apply indexr_map' in ht. destruct ht as [T' [? ?]]. subst. specialize (s x T' H0). destruct s as [K' [? ?]]. 
    pose hidx as hidx'. rewrite indexr_skip in hidx'; auto. rewrite e in hidx'. inversion hidx'; subst. clear hidx'.
    specialize (valt_extend' T' JK K1 K vk h WFJ). intros. remember ((haskind_extend T' JK K K1 h)) as hext. specialize (hk_unique _ _ _ hext hk0). intros; subst. rewrite <- H3.
    rewrite envkv_cons_skip with (IX := e). auto.
    apply indexr_var_some' in hidx. simpl in hidx. lia.
Qed.

Lemma envt_extendk: forall E G JT JK h2 K1 (vk: val_kind K1) U
    (hk: has_kind JK U K1) (Wfd : WfΔ JT JK), 
    env_type E G JT JK h2 ->
    vstp K1 vk (val_type hk h2) ->
    likeFunc K1 vk ->
    env_type E (map (splice (length JK) 1) G) (U :+: JT) (K1::JK) (envkv_cons JK K1 vk h2).
Proof.
  intros.
  remember H as WFE. clear HeqWFE.
  destruct H as (?& Wfft & Wfdt & ?). 
  split. rewrite map_length. eauto.
  split. eapply envfc_extend; eauto. 
  split. eapply envdt_extend; eauto. 
  intros x T IX.
  eapply indexr_map' in IX. destruct IX as (T' & IX & ?).
  eapply WFE in IX as IX. destruct IX as (v2 & ? & ? & ?).
  exists v2. subst T.
  exists (haskind_extend _ _ _ _ x0).
  split. eauto.
  edestruct valt_extend. eauto.
Qed.


(* Equivalence *)

Lemma has_kind_subst_inverse : forall T2 J J' T1 K1 K2,
    has_kind (J'++J) (subst T2 (length J) (splice (length J) (length J') T1)) K2 ->
    has_kind J T1 K1 ->
    has_kind (J' ++ K1 :: J) T2 K2.
Proof.
  induction T2; intros; simpl in H.
  - dependent destruction H. constructor.
  - dependent destruction H. constructor.
  - dependent destruction H. constructor.
  - destruct (Nat.eq_dec i (length J)); subst.
      constructor. rewrite indexr_skips; auto. rewrite indexr_head.
      apply (haskind_extend_mult J') in H0. specialize (hk_unique' _ _ _ H0 _ H); intros. congruence.
    dependent destruction H. bdestruct (i <? (length J)). constructor.
      rewrite indexr_skips; auto. rewrite indexr_skips in e; auto. rewrite indexr_skip; auto. simpl; lia.
      constructor. replace i with (S (i - 1)). rewrite <- indexr_insert_ge. auto. lia. lia.
  - dependent destruction H. constructor; auto. eapply IHT2_1; eauto. eapply IHT2_2; eauto.
  - dependent destruction H. apply k_all with (K1:=K0). eapply IHT2_1; eauto. specialize (IHT2_2 J (K0 :: J') T1 K1 KTpe). apply IHT2_2; auto. simpl. rewrite splice_acc in H0. auto.
  - dependent destruction H. constructor; auto. specialize (IHT2 J (k :: J') T1 K1 K2). apply IHT2; auto. simpl. rewrite splice_acc in H. auto.
  - dependent destruction H. apply k_tapp with (K1 := K0). eapply IHT2_1; eauto. eapply IHT2_2; eauto.
  - dependent destruction H. constructor. apply IHT2 with (T1:=T1); auto.
  - dependent destruction H. constructor. apply IHT2 with (T1:=T1); auto.
Qed.

(* syntactic shape before substitution, anti-substitution lemma *)
Lemma has_kind_subst1_inverse : forall J T1 T2 K1 K,
    has_kind J T1 K1 ->
    has_kind J (subst T2 (‖ J ‖) T1) K ->
    has_kind (K1 :: J) T2 K.
Proof.
  intros. specialize (has_kind_subst_inverse T2 J [] T1 K1 K). simpl. rewrite splice_zero. auto.
Qed.

(* type equivalence preserves kinds *)
Lemma eq_type_preserve_kind : forall J T1 T2 K (heq: eq_type J T1 T2),
  (has_kind J T1 K -> has_kind J T2 K) * (has_kind J T2 K -> has_kind J T1 K).
Proof.
  intros. generalize dependent K. induction heq; auto; intros.
  - specialize (IHheq K); destruct IHheq. auto.
  - specialize (IHheq1 K); destruct IHheq1. auto. specialize (IHheq2 K); destruct IHheq2. auto.
  - specialize (IHheq1 K); destruct IHheq1. auto. specialize (IHheq2 K); destruct IHheq2. auto. split; intros.
    dependent destruction H. constructor; auto.
    dependent destruction H. constructor; auto.
  - split; intros. dependent destruction H.
    specialize (IHheq1 K1); destruct IHheq1. auto. specialize (IHheq2 KTpe ); destruct IHheq2. apply k_all with (K1 := K1); auto. 
    specialize (hk_unique' _ _ _ H _ h); intros; subst. auto. 
    dependent destruction H. 
    specialize (IHheq1 K1); destruct IHheq1. auto. specialize (IHheq2 KTpe ); destruct IHheq2. apply k_all with (K1 := K1); auto.
    apply h3. apply h0 in h. specialize (hk_unique' _ _ _ h _ H). intros; subst; congruence.
  - split; intros.
    dependent destruction H. constructor. specialize (IHheq K2); destruct IHheq.  auto.
    dependent destruction H. constructor. specialize (IHheq K2); destruct IHheq. auto.
  - split; intros; dependent destruction H.
    apply k_tapp with (K1 := K1). specialize (IHheq1 (KArr K1 K2)); destruct IHheq1. auto. auto. specialize (IHheq2 K1); destruct IHheq2; auto.  
    apply k_tapp with (K1 := K1). specialize (IHheq1 (KArr K1 K2)); destruct IHheq1. auto. auto. specialize (IHheq2 K1); destruct IHheq2; auto.
  - subst. split; intros. 
    dependent destruction H. dependent destruction H. apply hask_subst1' with (K1 := K0); auto. rewrite splice_zero; auto.
    apply (k_tapp) with (K1:=K1); auto. constructor. rewrite splice_zero in H.
    eapply has_kind_subst1_inverse; eauto.
  - specialize (IHheq KTpe); destruct IHheq. split; intros.
    dependent destruction H. constructor. auto.  
    dependent destruction H. constructor. auto.
  - specialize (IHheq KTpe); destruct IHheq. split; intros.
    dependent destruction H. constructor. auto.  
    dependent destruction H. constructor. auto.
  - split; intros. 
    dependent destruction H. auto.
    specialize (hk_unique' _ _ _ h _ H). intros; subst. constructor; auto. constructor; auto.
  - split; intros. 
    dependent destruction H. auto.
    specialize (hk_unique' _ _ _ h0 _ H). intros; subst. constructor; auto. constructor; auto.
Defined.

Lemma eq_type_preserve_kind' : forall {J T1 T2 K},
  eq_type J T1 T2 ->
  has_kind J T1 K -> has_kind J T2 K.
Proof.
  intros. specialize (eq_type_preserve_kind _ _ _ K H). intros. destruct H1; auto.
Qed.


Lemma stp_preserve_kind : forall JT JK T1 T2 K,
  WfΔ JT JK ->
  stp JT JK T1 T2 ->
  (has_kind JK T1 K -> has_kind JK T2 K) * (has_kind JK T2 K -> has_kind JK T1 K).
Proof.
  intros. rename H into Hwf. generalize dependent K. induction H0; intros; simpl.
  - split; intros; auto.
  - destruct (IHstp1 Hwf K0). destruct (IHstp2 Hwf K0). auto.
  - split; intros. specialize (hk_unique' _ _ _ h _ H); intros. subst. constructor. dependent destruction H. auto.
  - split; intros. dependent destruction H; auto. specialize (hk_unique' _ _ _ h _ H). intros; subst. constructor.
  - destruct (IHstp1 Hwf K). destruct (IHstp2 Hwf K). split; intros. dependent destruction H; constructor; auto. dependent destruction H; constructor; auto.
  - split; auto.
  - split; intros. 
    dependent destruction H. destruct Hwf as [HL Hwf]. destruct (Hwf x T e) as [Kx [? ?]]. specialize (indexr_unique e0 e1). intros; subst. auto.
    constructor. destruct Hwf as [HL Hwf]. destruct (Hwf x T e) as [Kx [? ?]]. specialize (hk_unique' _ _ _ H _ h0). intros; subst. auto.  
  - assert (Hwf': WfΔ (U2 :+: JT) (K1 :: JK)). apply WfΔ_weaken; auto. destruct (IHstp2 Hwf' KTpe). destruct (IHstp1 Hwf K1). split; intros.
    dependent destruction H. specialize (h2 h). specialize (hk_unique' _ _ _ h2 _ H). intros; subst. eapply k_all; eauto.
    dependent destruction H. specialize (hk_unique' _ _ _ h _ H). intros; subst. eapply k_all; eauto.
  - assert (WfΔ ((TopK K1) :+: JT) (K1 :: JK)). apply WfΔ_weaken; auto. apply hask_TopK.
    split; intros. 
    dependent destruction H1. constructor. destruct (IHstp H K2); auto. 
    dependent destruction H1. constructor. destruct (IHstp H K2); auto.
  - split; intros; dependent destruction H.
    apply k_tapp with (K1:=K1); auto. destruct (IHstp Hwf (KArr K1 K2)); auto.
    apply k_tapp with (K1:=K1); auto. destruct (IHstp Hwf (KArr K1 K2)); auto.
  - (* s_eq *) intros. split; intros.
    specialize (hk_unique' _ _ _ h _ H); intros; congruence.
    specialize (hk_unique' _ _ _ h0 _ H); intros; congruence.
  (* dom and range *)
  - specialize (IHstp Hwf KTpe); destruct IHstp. split; intros.
    dependent destruction H. constructor; auto. dependent destruction H. constructor; auto.
  - specialize (IHstp Hwf KTpe); destruct IHstp. split; intros.
    dependent destruction H. constructor; auto. dependent destruction H. constructor; auto.
Defined.

Lemma stp_preserve_kind' : forall {JT JK T1 T2 K},
  WfΔ JT JK ->
  stp JT JK T1 T2 ->
  has_kind JK T1 K -> has_kind JK T2 K.
Proof.
  intros. specialize (stp_preserve_kind _ _ _ _ K H H0). intros. destruct H2; auto.
Qed.


(* ---------- LR fundamental property of equiv, stp ---------- *)

Lemma val_type_irrel : forall J T K (WFJ: env_kv J) (h1 h2: has_kind J T K),
  val_type h1 WFJ = val_type h2 WFJ.
Proof.
  intros. specialize (hk_unique J T K h1 h2); intros; subst; auto.
Qed.

Lemma val_type_veq_irrel : forall J T K (WFJ: env_kv J) (h1 h2: has_kind J T K),
  veq K (val_type h1 WFJ) (val_type h2 WFJ).
Proof.
  intros. specialize (hk_unique J T K h1 h2); intros; subst. apply veq_refl.
Qed.

Lemma vstp_top : forall K (VT : val_kind K) JK WFJ (hk : has_kind JK (TopK K) K),
  vstp K VT (val_type hk WFJ).
Proof.
  induction K; intros.
  - simpl; intros. simpl in hk. dependent destruction hk. simpl. unfold vt_any; auto. 
    destruct (pols s); auto. intros. discriminate.
  - simpl in VT. intros vt. fold val_kind in vt.
    dependent destruction hk. simpl. apply IHK2.
Qed.

Lemma vstp_top' : forall K (VT : val_kind K) JK WFJ (hk : has_kind JK TTop K),
  vstp K VT (val_type hk WFJ).
Proof.
  intros. dependent destruction hk. apply vstp_top.
Qed.

Lemma vstp_bot : forall K (VT : val_kind K) JK WFJ (hk : has_kind JK (BotK K) K),
  vstp K (val_type hk WFJ) VT.
Proof.
  induction K; intros.
  - simpl; intros. simpl in hk. dependent destruction hk. simpl. unfold vt_bot; auto. 
    destruct (pols s); auto. intros. discriminate.
  - simpl in VT. intros vt. fold val_kind in vt.
    dependent destruction hk. simpl. apply IHK2.
Qed.

Lemma vstp_bot' : forall K (VT : val_kind K) JK WFJ (hk : has_kind JK TBot K),
  vstp K (val_type hk WFJ) VT.
Proof.
  intros. dependent destruction hk. apply vstp_bot.
Qed.



Lemma veq_tpe_propext : forall (VT1 VT2 : tpe),
  (forall v s, VT1 v s <-> VT2 v s) -> VT1 = VT2.
Proof.
  intros. specialize (veq_eq_ext KTpe VT1 VT2). intros. destruct H0. simpl in H0. auto.
Qed.

Lemma val_type_equiv : forall J T1 T2 K (h1: has_kind J T1 K) (h2: has_kind J T2 K) (WFJ : env_kv J),
  eq_type (J) T1 T2 ->
  veq K (val_type h1 WFJ) (val_type h2 WFJ).
Proof.
  intros. generalize dependent K. induction H; intros.
  - apply val_type_veq_irrel; auto.
  - specialize (IHeq_type WFJ _ h2 h1). apply veq_symm; auto.
  - specialize (eq_type_preserve_kind' H h1). intros. specialize (IHeq_type2 WFJ K H1 h2). specialize (IHeq_type1 WFJ K h1 H1). eapply veq_trans; eauto.
  - dependent destruction h1. dependent destruction h2. simpl; intros. split; intros.
    + dependent destruction s. 
      * dependent destruction v; auto. simpl; intros. destruct (IHeq_type1 WFJ KTpe h1_1 h2_1 vx sl_root). specialize (H1 vx (H4 H2)). 
        destruct H1 as [vy [? ?]]. exists vy; split; auto. destruct (IHeq_type2 WFJ KTpe h1_2 h2_2 vy sl_root).
        auto.
      (* dom and range *)
      * unfold vt_fun in H1. simpl. specialize (IHeq_type1 WFJ KTpe h1_1 h2_1). apply veq_eq_ext in IHeq_type1. destruct s. congruence. specialize (IHeq_type2 WFJ KTpe h1_2 h2_2). apply veq_eq_ext in IHeq_type2. congruence.
    + dependent destruction s. 
      * dependent destruction v; auto. simpl; intros. destruct (IHeq_type1 WFJ KTpe h1_1 h2_1 vx sl_root). specialize (H1 vx (H3 H2)). 
        destruct H1 as [vy [? ?]]. exists vy; split; auto. destruct (IHeq_type2 WFJ KTpe h1_2 h2_2 vy sl_root). auto.
      (* dom and range *)
      * unfold vt_fun in H1. simpl. specialize (IHeq_type1 WFJ KTpe h1_1 h2_1). apply veq_eq_ext in IHeq_type1. destruct s. congruence.  specialize (IHeq_type2 WFJ KTpe h1_2 h2_2). apply veq_eq_ext in IHeq_type2. congruence.
  - dependent destruction h1. dependent destruction h2. simpl. intros.
    specialize (hk_unique' _ _ _ h _ h1_1); intros; subst.
    specialize (eq_type_preserve_kind' H h); intros. specialize (hk_unique' _ _ _ H1 _ h2_1); intros; subst. 
    split; intros.
    + dependent destruction s; auto. dependent destruction v; auto. simpl; intros. specialize (H2 T0). apply (@vstp_veq_r _ _ (val_type h1_1 WFJ)) in h0. 2: { apply veq_symm. apply (IHeq_type1 WFJ K2 h1_1 h2_1). } specialize (H2 h0).
      destruct H2 as [vy [? ?]]. auto. exists vy; split; auto. specialize (IHeq_type2 (envkv_cons J K2 T0 WFJ) KTpe h1_2 h2_2). 
      apply IHeq_type2; auto.
    + dependent destruction s; auto. dependent destruction v; auto. simpl; intros. specialize (H2 T0). apply (@vstp_veq_r _ _ (val_type h2_1 WFJ)) in h0. 2: { apply (IHeq_type1 WFJ K2 h1_1 h2_1). } specialize (H2 h0).
      destruct H2 as [vy [? ?]]. auto. exists vy; split; auto. specialize (IHeq_type2 (envkv_cons J K2 T0 WFJ) KTpe h1_2 h2_2). 
      apply IHeq_type2; auto.
  - dependent destruction h1. dependent destruction h2. simpl; intros. fold val_kind in vt.
    apply veq_eq_ext in H0. subst. 
    specialize (IHeq_type (envkv_cons J K1 vt' WFJ) K2 h1 h2). auto.
  - dependent destruction h1. dependent destruction h2. simpl.
    specialize (eq_type_preserve_kind' H0 h1_2); intros. specialize (hk_unique' _ _ _ h2_2 _ H1). clear H1. intros; subst.
    specialize (IHeq_type1 WFJ (KArr K1 K2) h1_1 h2_1). 
    specialize (IHeq_type2 WFJ (K1) h1_2 h2_2).
    simpl in IHeq_type1. specialize (IHeq_type1 (val_type h1_2 WFJ) (val_type h2_2 WFJ) IHeq_type2). auto.
  - dependent destruction h1. simpl. dependent destruction h1_1. simpl. erewrite valt_subst1'; eauto. unfold hask_subst1'.
    unfold eq_rect. remember (splice_zero T1 (length J)).
    clear Heqe.
    dependent destruction e. apply veq_eq_ext.
    apply val_type_irrel.
  - (* Dom *) dependent destruction h1. dependent destruction h2. simpl.
    specialize (IHeq_type WFJ KTpe h1 h2). intros. 
    apply veq_eq_ext in IHeq_type. rewrite IHeq_type. split; auto.
  - (* Range *) dependent destruction h1. dependent destruction h2. simpl.
    specialize (IHeq_type WFJ KTpe h1 h2). intros. 
    apply veq_eq_ext in IHeq_type. rewrite IHeq_type. split; auto.
  - dependent destruction h1. dependent destruction h1.
    specialize (hk_unique _ _ _ h1_1 h). specialize (hk_unique _ _ _ h1_2 h0). specialize (hk_unique _ _ _ h2 h). intros; subst.
    simpl. unfold vt_dom; simpl. intros. split; auto.
  - dependent destruction h1. dependent destruction h1.
    specialize (hk_unique _ _ _ h1_1 h). specialize (hk_unique _ _ _ h1_2 h0). specialize (hk_unique _ _ _ h2 h0). intros; subst.
    simpl. unfold vt_range; simpl. intros. split; auto.
Defined.

Lemma val_type_equiv' : forall J T1 T2 K (h1: has_kind J T1 K) (h2: has_kind J T2 K) (WFJ : env_kv J),
  eq_type (J) T1 T2 ->
  val_type h1 WFJ = val_type h2 WFJ.
Proof.
  intros. apply veq_eq_ext. apply val_type_equiv; auto.
Qed.


Lemma vstp_stp : forall JK JT K T1 T2 WFJ (WFD : env_dt JT JK WFJ) (wfd: WfΔ JT JK) (h1: has_kind JK T1 K) (h2: has_kind JK T2 K), 
  stp JT JK T1 T2 ->
  vstp K (val_type h1 WFJ) (val_type h2 WFJ).
Proof.
  intros. generalize dependent K. generalize dependent wfd. induction H; intros.
  - dependent destruction h1. dependent destruction h2. simpl; intros. destruct (pols s); auto.
  - specialize (stp_preserve_kind' wfd H h1). intros. 
    specialize (IHstp1 WFJ WFD wfd K0 h1 H1). specialize (IHstp2 WFJ WFD wfd K0 H1 h2). eapply vstp_trans; eauto.
  - apply vstp_top'.
  - apply vstp_bot'.
  - dependent destruction h1. dependent destruction h2. simpl. intros.
    specialize (IHstp1 WFJ WFD wfd KTpe h2_1 h1_1). specialize (IHstp2 WFJ WFD wfd KTpe h1_2 h2_2). simpl in IHstp1, IHstp2. induction s; simpl.
    + intros. dependent destruction v; auto. intros. 
      specialize (IHstp1 vx sl_root); simpl in IHstp1. specialize (H1 vx (IHstp1 H2)). destruct H1 as [vy [? ?]].
      exists vy. split; auto. specialize (IHstp2 vy sl_root). auto.
    + specialize (IHstp1 v s). specialize (IHstp2 v s).
      destruct a; simpl. destruct (pols s) eqn:Hp; intros; auto. destruct (pols s) eqn:Hp; intros; auto.
  - specialize (hk_unique _ _ _ h1 h2). intros; subst. apply vstp_refl.
  - dependent destruction h1; simpl. unfold env_dt in WFD. apply WFD. auto.
  - dependent destruction h1. dependent destruction h2. specialize (stp_preserve_kind' wfd H h). intros. specialize (hk_unique' _ _ _ H1 _ h1_1); intros; subst. clear H1. 
    specialize (hk_unique' _ _ _ h _ h2_1); intros; subst. specialize (hk_unique _ _ _ h h2_1); intros; subst.
    specialize (IHstp1 WFJ WFD wfd K2 h2_1 h1_1). simpl; intros. dependent destruction s; simpl; auto.
    + destruct v; auto. simpl; intros. assert (vstp K2 T1 (val_type h1_1 WFJ)). { eapply vstp_trans; eauto. } specialize (H1 T1 H2 hlf). 
      destruct H1 as [vy [? ?]]. exists vy. split; auto. 
      pose (envkv_cons JK K2 T1 WFJ) as HEK.
      assert (HED : env_dt (U2 :+: JT) (K2 :: JK) HEK). { apply envdt_extend with (hk:=h2_1); auto. }
      pose (WfΔ_weaken JT JK wfd U2 K2 h2_1) as HEd.
      specialize (IHstp2 HEK HED HEd KTpe h1_2 h2_2). unfold vstp in IHstp2. specialize (IHstp2 vy sl_root). simpl in IHstp2. auto.
    + destruct s; simpl. destruct (pols s0); simpl; intros; auto. destruct (pols s0); simpl; intros; auto.
  - dependent destruction h1. dependent destruction h2. intros VT. simpl. 
    pose ((envkv_cons JK K1 VT WFJ)) as HEK.
    pose (envkv_cons JK K1 (val_type (hask_TopK K1 JK) WFJ) WFJ) as HEK'.
    assert (HED : env_dt ((TopK K1) :+: JT) (K1 :: JK) HEK). { apply envdt_extend with (hk:=(hask_TopK K1 JK)); auto. apply vstp_top. }
    pose (WfΔ_weaken JT JK wfd (TopK K1) K1 (hask_TopK K1 JK)) as HEd.
    specialize (IHstp HEK HED HEd K2 h1 h2). auto. 
  - dependent destruction h1. dependent destruction h2. simpl.
    specialize (hk_unique' _ _ _ h1_2 _ h2_2); intros; subst. specialize (hk_unique _ _ _ h1_2 h2_2); intros; subst.
    specialize (IHstp WFJ WFD wfd (KArr K0 K2) h1_1 h2_1). apply IHstp.
  - rewrite val_type_equiv' with (h2:=h2); auto. apply vstp_refl.
  (* dom and range *)
  - dependent destruction h1; dependent destruction h2. simpl; intros.
    specialize (IHstp WFJ WFD wfd KTpe h2 h1). simpl in IHstp. induction s; intros. 
    + simpl. intros. unfold vt_dom in *. specialize (IHstp v [sl_dom]). simpl in IHstp. auto.
    + simpl. destruct a; unfold vt_dom. 
      specialize (IHstp v (sl_dom :: sl_dom :: s)); simpl in IHstp. destruct (pols s) eqn:Hq; simpl. simpl in IHstp. auto. simpl in IHstp; auto.
      specialize (IHstp v (sl_dom :: sl_range :: s)); simpl in IHstp. destruct (pols s) eqn:Hq; simpl. simpl in IHstp. auto. simpl in IHstp; auto.
  
  - dependent destruction h1; dependent destruction h2. simpl; intros.
    specialize (IHstp WFJ WFD wfd KTpe h1 h2). simpl in IHstp. induction s; intros.
    + simpl. unfold vt_range. specialize (IHstp v [sl_range]); simpl in IHstp. auto.
    + simpl. destruct a; unfold vt_range in *.
      specialize (IHstp v (sl_range :: sl_dom :: s)); simpl in IHstp. auto. 
      specialize (IHstp v (sl_range :: sl_range :: s)); simpl in IHstp. auto. 
Qed.


(* [vstp_stp] at kind KTpe and the root path *)
Lemma val_type_stp : forall JT JK T1 T2 (hs: stp JT JK T1 T2) (h1: has_kind JK T1 KTpe) (h2: has_kind JK T2 KTpe) (WFJ : env_kv JK) (WFD: env_dt JT JK WFJ) (wfd : WfΔ JT JK) vx,
  val_type h1 WFJ vx sl_root -> val_type h2 WFJ vx sl_root.
Proof.
  intros. specialize (vstp_stp JK JT KTpe T1 T2 WFJ WFD wfd h1 h2 hs).
  intros. simpl in H0. specialize (H0 vx sl_root); simpl in H0. auto.
Qed. 



(* ---------- LR compatibility lemmas  ---------- *)

Lemma sem_true: forall G JT JK,
    sem_type G JT JK ttrue TBool.
Proof.
  intros.
  intros E WFJ WFE.
  exists (vbool true).
  exists (k_bool JK).
  split.
  - exists 0. intros. destruct n. lia. simpl. eauto.
  - simpl. eauto.
Qed.

Lemma sem_false: forall G JT JK,
    sem_type G JT JK tfalse TBool.
Proof.
  intros.
  intros E WFJ WFE.
  exists (vbool false).
  exists (k_bool JK).
  split.
  - exists 0. intros. destruct n. lia. simpl. eauto.
  - simpl. eauto.
Qed.

Lemma sem_var: forall G JT JK x T,
    indexr x G = Some T ->
    sem_type G JT JK (tvar x) T.
Proof.
  intros.
  intros E WFJ WFΔ WFE.
  eapply WFE in H as IX. destruct IX as (v & h1 & IX & VX).
  exists v.
  eexists h1.
  split.
  - exists 0. intros. destruct n. lia. simpl. rewrite IX. eauto.
  - eauto.
Qed.

Lemma sem_abs: forall G JT JK t T1 T2,
    sem_type (T1::G) JT JK t T2 ->
    has_kind JK T1 KTpe ->
    has_kind JK T2 KTpe ->
    sem_type G JT JK (tabs t) (TFun T1 T2).
Proof.
  intros ? ? ? ? ? ? HY W1 W2. intros E WFJ WFΔ WFE.
  eexists _.
  exists (k_fun _ _ _ W1 W2).
  split.
  - exists 0. intros. destruct n. lia. simpl. eauto.
  - simpl. intros vx VX.
    edestruct HY as (vy & ? & ? & ? ). auto. eauto. eapply envt_extend; eauto.
    specialize (hk_unique _ _ _ W2 x). intros. subst.
    exists vy. split. eauto. eauto.
Qed.

Lemma sem_app: forall G JT JK f t T1 T2,
    sem_type G JT JK f (TFun T1 T2) ->
    sem_type G JT JK t T1 ->
    sem_type G JT JK (tapp f t) T2.
Proof.
  intros ? ? ? ? ? ? ? HF HX. intros H WFJ WFΔ WFE.
  destruct (HF H WFJ WFΔ WFE) as (vf & h1f & STF & VF).
  destruct (HX H WFJ WFΔ WFE) as (vx & h1x & STX & VX).
  dependent destruction h1f.
  destruct vf; simpl in VF; intuition.
  replace h1x with h1f1 in *. 2: eapply hk_unique.
  edestruct VF as (vy & STY & VY). eauto.
  exists vy.
  exists h1f2.
  split.
  - destruct STF as (n1 & STF).
    destruct STX as (n2 & STX).
    destruct STY as (n3 & STY).
    exists (1+n1+n2+n3). intros. destruct n. lia.
    simpl. rewrite STF, STX, STY. 2,3,4: lia.
    eauto.
  - eauto.
Qed.



Lemma sem_tabs: forall G JT JK t K1 U T2,
    sem_type (map (splice (length JK) 1) G) (U :+: JT) (K1::JK) t T2 ->
    has_kind JK U K1 ->
    has_kind (K1::JK) T2 KTpe ->
    sem_type G JT JK (ttabs t) (TAll U T2).
Proof.
  intros ? ? ? ? ? ? ? HY W1 W2. intros E WFJ WFΔ WFE.
  eexists _.
  eexists (k_all _ _ _ _ W1 W2).
  split.
  - exists 0. intros. destruct n. lia. simpl. eauto.
  - simpl. intros VK1 VStp h1f.  
    edestruct HY as (vy & ? & ? & ?). apply WfΔ_weaken; auto. eapply envt_extendk; eauto.
    specialize (hk_unique _ _ _ W2 x). intros. subst.
    exists vy. split. eauto. eauto.
Qed.

Lemma sem_tapp: forall G JT JK t T1 T2,
    sem_type G JT JK t (TAll T1 T2) ->
    sem_type G JT JK (ttapp t T1) (subst T2 (length JT) T1).
Proof.
  intros ? ? ? ? ? ? HF. intros E WFJ WFΔ WFE.
  destruct (HF E WFJ WFΔ WFE) as (vf & h1f & STF & VF).
  dependent destruction h1f.
  destruct vf; simpl in VF; intuition.
  assert (‖JK‖ = ‖JT‖). { destruct WFΔ. auto. } rewrite <- H.
  remember (val_type h1f1 WFJ) as T1K. remember (val_type h1f2 (envkv_cons JK K1 T1K WFJ)) as UK.
  edestruct (VF T1K) as (vy & STY & VY). { subst. destruct WFE as [? [? [WFD ?]]]. eapply vstp_refl. }
  subst T1K. eapply valt_functionality. destruct WFE as [? [? [WFD ?]]]; auto.
  exists vy.
  exists (hask_subst1 _ _ _ _ h1f2 h1f1).
  split.
  - destruct STF as (n1 & STF).
    destruct STY as (n2 & STY).
    exists (1+n1+n2). intros. destruct n. lia. simpl. rewrite STF, STY. 2,3: lia. eauto.
  - erewrite <-valt_subst1. 2: eauto. auto.
Qed.

Lemma sem_stp: forall G JT JK t T1 T2, stp JT JK T1 T2 ->
    has_kind JK T2 KTpe ->
    has_type G JT JK t T1 ->
    sem_type G JT JK t T1 ->
    sem_type G JT JK t T2.
Proof.
  intros ?????? HS HK HW HX. intros H WFJ Hwf WFE.
  edestruct HX as (vx & h1 & A & VX). auto. eauto.
  eexists vx.
  exists HK.
  split.
  - eauto.
  - eapply val_type_stp; eauto. destruct WFE as [? [? [? ?]]]; auto. 
Qed. 


Lemma sem_app_dom_range: forall G JT JK f t TF, 
  sem_type G JT JK f TF ->
  sem_type G JT JK t (TDom TF) ->
  sem_type G JT JK (tapp f t) (TRange TF).
Proof.
  intros ? ? ? ? ? ? HF HX. intros E V WFD WFE.
  destruct (HF E V WFD WFE) as (vf & hTF & STF & VF).
  destruct (HX E V WFD WFE) as (vx & hTX & STX & VX).
  dependent destruction hTX. specialize (hk_unique _ _ _ hTX hTF). intros; subst.
  simpl in VX. unfold vt_dom in VX. 
  destruct WFE as [? [? [? ?]]].
  specialize (valt_functionality V H0 hTF). intros hlf. simpl in hlf. unfold likeFunctionType in hlf. specialize (hlf vf sl_root VF vx). simpl in hlf. specialize (hlf VX).
  destruct hlf as (hlf & VFF).
  destruct (VFF) as (ty & EVY & vy & STY & VY). subst vf. 
  unfold exp_type. exists vy. exists (k_range JK TF hTF). split.
  - destruct STF as (n1 & STF). destruct STX as (n2 & STX). 
    destruct STY as (n3 & STY). exists (1+n1+n2+n3). intros. destruct n. lia.
    simpl. rewrite STF, STX, STY. 2,3,4: lia. eauto.
  - simpl. unfold vt_range. auto.
Qed.


(* ---------- LR fundamental property  ---------- *)

Theorem fundamental: forall G JT JK t T,
    has_type G JT JK t T ->
    sem_type G JT JK t T.
Proof.
  intros ? ? ? ? ? W.
  induction W.
  - eapply sem_true; eauto.
  - eapply sem_false; eauto.
  - eapply sem_var; eauto.
  - eapply sem_abs; eauto.
  - eapply sem_app; eauto.
  - eapply sem_tabs; eauto. 
    { intros ? ? ? ?. pose hd as hd'. destruct hd' as [HL ?]. unfold J_cons in HL. rewrite map_length in HL. simpl in HL. inversion HL. rewrite H2 in *. apply IHW; auto. } 
  - eapply sem_tapp; eauto.
  - eapply sem_stp; eauto.
    (* t_app_dom_range *)
  - eapply sem_app_dom_range; eauto.
Qed.

Corollary safety: forall t T,
  has_type [] [] [] t T ->
  exp_type [] [] (envkv_nil) t T.
Proof.
  intros. eapply fundamental in H as ST; eauto.
  edestruct (ST []) as (v & ? & ? & ?). 
  unfold WfΔ. split; auto. intros. inversion H0.
  eapply envt_empty.
  exists v, x. intuition. eapply H1.
Qed.





(* ---------- examples  ---------- *)

Lemma t_range_eval : forall G JT JK t T1 T2,
  has_type G JT JK t (TRange (TFun T1 T2)) ->
  has_kind JK T1 KTpe ->
  has_kind JK T2 KTpe ->
  has_type G JT JK t T2.
Proof.
  intros. eapply t_sub. eauto. eapply s_eq. constructor; constructor; auto. eauto. eapply q_range; eauto. auto.
Qed.

Lemma t_dom_eval : forall G JT JK t T1 T2,
  has_type G JT JK t T1 ->
  has_kind JK T1 KTpe ->
  has_kind JK T2 KTpe ->
  has_type G JT JK t (TDom (TFun T1 T2)).
Proof.
  intros. eapply t_sub. eauto. eapply s_eq. eauto. constructor; constructor; auto. eapply q_symm. eapply q_dom; eauto. constructor; constructor; auto.
Qed.

(* polymorphic id function: [T <: Top](x:T) -> T  *)

Definition polyId := ttabs (tabs (tvar 0)). 

Definition polyIdType := TAll TTop (TFun (TVar 0) (TVar 0)). 

Lemma polyIdHasType:
  has_type [] [] [] polyId polyIdType.
Proof.
  eapply t_tabs with (K1 := KTpe). simpl. unfold J_cons; simpl. 
  eapply t_abs. eapply t_var. simpl; auto. constructor; auto. constructor; auto.
  constructor; auto. constructor; constructor; auto.
Qed.

Lemma polyIdAppliedHasType:
  has_type [] [] [] (ttapp polyId TBool) (TFun TBool TBool).
Proof.
  replace (TFun TBool TBool) with (subst (TFun (TVar 0) (TVar 0)) 0 TBool).
  eapply t_tapp. eapply t_sub. eapply polyIdHasType.
  eapply s_all with (K1 := KTpe). constructor. constructor. constructor. eapply s_fun; constructor.
  eapply k_all with (K1 := KTpe). constructor. constructor; constructor; constructor.
  simpl. auto.
Qed.


(* polymorphic eta expansion with dom and range: [F <: Top](f: F)(x: dom(F)) -> range(F)  *)

Definition idFun := tabs (tvar 0).

Definition etaFun := ttabs (tabs (tabs (tapp (tvar 0) (tvar 1)))).

Definition etaFunType' := TFun (TVar 0) (TFun (TDom (TVar 0)) (TRange (TVar 0))).

Definition etaFunType := TAll TTop etaFunType'.

Lemma etaHasType:
  has_type [] [] [] etaFun etaFunType.
Proof.
  eapply t_tabs with (K1 := KTpe). unfold J_cons; simpl.
  eapply t_abs; simpl. eapply t_abs. simpl.
  eapply t_app_dom_range; simpl. apply t_var; simpl; auto. apply t_var; simpl; auto. 
  1-2: constructor; constructor; auto. constructor; auto. 
  constructor; constructor; constructor; auto. constructor.
  unfold etaFunType'. constructor; constructor; auto. 1-2: constructor; constructor; auto.
Qed.

Lemma etaAppliedHasType:
  has_type [] [] [] (ttapp etaFun (TFun TBool TBool)) (subst etaFunType' 0 (TFun TBool TBool)).
Proof.
  eapply t_tapp. eapply t_sub. eapply etaHasType.
  (* narrow bound: TAll TTop etaFunType' <: TAll (TFun TBool TBool) etaFunType' *)
  eapply s_all with (K1 := KTpe).
  - constructor; constructor.
  - eapply s_top. constructor; constructor.
  - unfold etaFunType'. unfold J_cons; simpl.
    eapply s_fun. constructor.
    eapply s_fun.
    + eapply s_dom. constructor. eapply k_var; simpl; eauto.
    + eapply s_range. constructor. eapply k_var; simpl; eauto.
  - eapply k_all with (K1 := KTpe). constructor; constructor.
    unfold etaFunType'. constructor.
    + eapply k_var; simpl; eauto.
    + constructor.
      * eapply k_dom. eapply k_var; simpl; eauto.
      * eapply k_range. eapply k_var; simpl; eauto.
Qed.

Lemma etaWithArgHasType:
  has_type [] [] [] (tapp (tapp (ttapp etaFun (TFun TBool TBool)) idFun) ttrue) TBool.
Proof.
  eapply t_range_eval. 
  eapply t_app. 2: { eapply t_dom_eval with (T2:=TBool). eapply t_true. constructor. constructor. }
  eapply t_app. 2: { eapply t_abs with (T1:=TBool). eapply t_var. simpl. eauto. 1-2: constructor. }
  specialize etaAppliedHasType. intros. simpl in H. eauto.
  constructor. constructor. 
Qed.


End STLC.
