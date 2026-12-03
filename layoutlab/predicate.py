"""Compile explicit per-coordinate read predicates over mathematical integers."""
import z3

from .layout import SpecError, integer


def compile_predicate(rule,params,coords):
    def term(x):
        if type(x) is int: return z3.IntVal(x)
        if isinstance(x,str) and x in params: return params[x]
        if not isinstance(x,list) or not x: raise SpecError("Expected an integer mask expression")
        op=x[0]
        if op=="idx" and len(x)==2:
            axis=integer(x[1],"mask coordinate axis")
            if not 0<=axis<len(coords): raise SpecError("Mask coordinate axis out of range")
            return coords[axis]
        if len(x)!=3: raise SpecError("Invalid mask arithmetic arity")
        a=term(x[1])
        if op in ("div","mod"):
            n=integer(x[2],"mask divisor")
            if n<=0: raise SpecError("Mask divisor must be a positive integer literal")
            return a/n if op=="div" else a%n
        b=term(x[2])
        if op=="+": return a+b
        if op=="-": return a-b
        if op=="*": return a*b
        raise SpecError("Unknown mask arithmetic operator")
    def pred(node):
        if type(node) is bool: return z3.BoolVal(node)
        if not isinstance(node,list) or not node: raise SpecError("Expected a mask predicate")
        op=node[0]
        if op=="not" and len(node)==2: return z3.Not(pred(node[1]))
        if len(node)!=3: raise SpecError("Invalid mask predicate arity")
        a,b=node[1:]
        if op=="and": return z3.And(pred(a),pred(b))
        if op=="or": return z3.Or(pred(a),pred(b))
        if op=="<": return term(a)<term(b)
        if op=="<=": return term(a)<=term(b)
        if op=="=": return term(a)==term(b)
        raise SpecError("Unknown mask predicate operator")
    return pred(rule)
