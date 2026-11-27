||| Types and functions reused inside different specialiser modules
module Deriving.SpecialiseData.Helpers

import Language.Reflection.Compat
import Language.Reflection.Expr

export
prependS : String -> Name -> Name
prependS s n = UN $ Basic $ s ++ show n

||| Given a sequence of arguments, return list of argument name-BindVar pairs
export
argsToBindMap : Foldable f => f Arg -> List (Name, TTImp)
argsToBindMap = foldMap $ toList . map (\y => (y, bindVar y)) . name

||| Specialistaion-related constructor argument metadata
public export
record ArgMeta where
  constructor MkAMeta
  ||| The argument's type can be substituted by specialised type invocation
  isRecursiveArg : Bool
  ||| The argument's type contains a potential mutual recursion
  hasMutualRecursion: Bool
  ||| The argument is recursively specialised
  isRecursiveSpec : Bool

isSubstituteArg : ArgMeta -> Bool
isSubstituteArg (MkAMeta a _ b) = a || b

||| Specialisation-related constructor metadata
public export
record ConMeta where
  constructor MkCMeta
  ||| Metadata for each argument
  argMeta : List ArgMeta
  ||| Replacements to transform original argument's type to specialised type
  mToPRenames : SortedMap Name TTImp
  ||| Replacement to transform specialised type to original argument's type
  pToMRenames : SortedMap Name TTImp

export
hasSubstituteArgs: ConMeta -> Bool
hasSubstituteArgs = any isSubstituteArg . argMeta

export
countSubstituteArgs : ConMeta -> Nat
countSubstituteArgs = count isSubstituteArg . argMeta

argLHSTyNS : TTImp -> Namespace
argLHSTyNS p = do
  let (IVar _ n, _) = unApp p
    | _ => MkNS []
  MkNS [show $ dropNS n]

export
substitutedArgNames : Con -> ConMeta -> List (Name, Namespace)
substitutedArgNames con meta = do
  let recursiveArgPairs = List.filter (isSubstituteArg . snd) $ zip con.args meta.argMeta
  (\(a, am) => (fromMaybe "" $ name a, argLHSTyNS a.type) ) <$> recursiveArgPairs

||| Specialisation-related type metadata
public export
record TypeMeta where
  constructor MkTyMeta
  ||| Specialisation-related metadata for each constructor
  conMeta : List ConMeta

||| Generate a constructor binding where only recursive arguments are bound.
||| Said arguments are also aliased via `alias` function.
export
bindConRecArgsAliased : Con -> ConMeta -> (Name -> Name) -> TTImp
bindConRecArgsAliased con meta alias =
  reAppAny (var con.name) $ processArg <$> zip con.args meta.argMeta
  where
  maybeBind : Arg -> ArgMeta -> TTImp
  maybeBind a am = if isSubstituteArg am then bindVar $ alias $ fromMaybe "" a.name else `(_)

  processArg : (Arg, ArgMeta) -> AnyApp
  processArg (a@(MkArg _ ExplicitArg _ _), am) = PosApp $ maybeBind a am
  processArg (a, am) = NamedApp (fromMaybe "" a.name) $ maybeBind a am

||| Make an argument omega implicit if it is explicit
export
hideExplicitArg : Arg -> Arg
--                           v Using $= here doesn't compile
hideExplicitArg a = { piInfo := if a.piInfo == ExplicitArg then ImplicitArg else a.piInfo } a

export
makeArgM0 : Arg -> Arg
makeArgM0 = { count := M0 }
