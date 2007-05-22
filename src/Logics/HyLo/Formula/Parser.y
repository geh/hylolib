{
{-# OPTIONS_GHC -w #-}
{-
Copyright (C) HyLoRes 2002-2007. See AUTHORS file

This program is free software; you can redistribute it and/or
modify it under the terms of the GNU General Public License
as published by the Free Software Foundation; either version 2
of the License, or (at your option) any later version.

This program is distributed in the hope that it will be useful,
but WITHOUT ANY WARRANTY; without even the implied warranty of
MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
GNU General Public License for more details.

You should have received a copy of the GNU General Public License
along with this program; if not, write to the Free Software
Foundation, Inc., 59 Temple Place - Suite 330, Boston, MA  02111-1307,
USA.
-}

module Logics.HyLo.Formula.Parser

where

import Logics.HyLo.Formula.Lexer(HyLoToken(..), FilePos, line, col)

import Logics.HyLo.Signature.Simple(PropSymbol(..), NomSymbol(..), StateVar(..), RelSymbol(..))
import Logics.HyLo.Formula(Formula(..))
}

%name hyloAstBuilder
%tokentype { (HyLoToken, FilePos) }

%token
             begin           { (TokenBegin    , _) }
             end             { (TokenEnd      , _) }
             at              { (TokenAt       , _) }
             at2             { (TokenAt2      , _) }
             down            { (TokenDown     , _) }
             prop            { (TokenProp $$  , _) }
             nom             { (TokenNom $$   , _) }
             var             { (TokenVar $$   , _) }
             true            { (TokenTrue     , _) }
             false           { (TokenFalse    , _) }
             neg             { (TokenNeg      , _) }
             and             { (TokenAnd      , _) }
             or              { (TokenOr       , _) }
             dimp            { (TokenDimp     , _) }
             imp             { (TokenImp      , _) }
             box             { (TokenBox $$   , _) }
             boxinv          { (TokenBoxInv $$, _) }
             ubox            { (TokenUBox     , _) }
             dia             { (TokenDia $$   , _) }
             diainv          { (TokenDiaInv $$, _) }
             udia            { (TokenUDia     , _) }
             '('             { (TokenOB       , _) }
             ')'             { (TokenCB       , _) }
             ';'             { (TokenSC       , _) }
%right imp
%right dimp
%left or
%left and
%left box ubox boxinv dia udia diainv neg

%%

Input :: { [Formula NomSymbol PropSymbol RelSymbol StateVar] }
Input :
  begin Formulas end               { $2 }

Formulas :: { [Formula NomSymbol PropSymbol RelSymbol StateVar] }
Formulas :
  Formula                          { [$1] }
| Formula ';' Formulas             { $1:$3 }


Formula :: { Formula NomSymbol PropSymbol RelSymbol StateVar }
Formula :
  true                             { Top                       }
| false                            { Bot                       }
| var                              { SVar (StateVar   $1)      }
| nom                              { Nom  (NomSymbol  $1)      }
| prop                             { Prop (PropSymbol $1)      }
| dia    Formula                   { Diam (   RelSymbol $1) $2 }
| diainv Formula                   { Diam (InvRelSymbol $1) $2 }
| udia   Formula                   { E $2                      }
| box    Formula                   { Box (RelSymbol $1) $2     }
| boxinv Formula                   { Box (InvRelSymbol $1) $2  }
| ubox Formula                     { A $2                      }
| Formula dimp Formula             { $1 :<-->: $3              }
| Formula imp Formula              { $1 :-->: $3               }
| neg Formula                      { Neg $2                    }
| Formula and Formula              { $1 :&: $3                 }
| Formula or Formula               { $1 :|: $3                 }
| nom at Formula                   { At   (NomSymbol $1) $3    }
| at2 nom Formula                  { At   (NomSymbol $2) $3    }
| var at Formula                   { Atv  (StateVar  $1) $3    }
| at2 var Formula                  { Atv  (StateVar  $2) $3    }
| down '(' var  Formula ')'        { Down (StateVar  $3) $4    }
| '(' Formula ')'                  { $2 }

{
happyError :: [(HyLoToken, FilePos)] -> a
happyError ((_, fp):_) = error ("Parse error near line " ++
                                   (show $ line fp) ++
                                   ", col. " ++
                                   (show $ col fp))
}
