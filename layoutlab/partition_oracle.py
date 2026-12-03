"""Exact partition checks from sparse forward maps."""
from .oracle import enumerate_view,replay_view,check_domain


def check_partition(spec,params):
    target=enumerate_view(spec["target"],params)
    owned={}
    for piece in spec["pieces"]:
        view=enumerate_view(piece,params)
        if view.shape!=target.shape or owned.keys()&view.cells.keys(): return False
        owned.update(view.cells)
    return owned==target.cells


def replay_partition(spec,w):
    params=w["parameters"]
    check_domain(spec,params)
    target=replay_view(spec["target"],params)
    parts=[replay_view(p,params) for p in spec["pieces"]]
    if "piece" in w:
        i=w["piece"]
        if type(i) is not int or not 0<=i<len(parts): return False
        return (target.shape!=parts[i].shape and w["target_shape"]==list(target.shape)
                and w["piece_shape"]==list(parts[i].shape))
    if any(p.shape!=target.shape for p in parts): return False
    idx=w["index"]
    if len(idx)!=len(target.shape) or any(type(i) is not int or not 0<=i<n for i,n in zip(idx,target.shape)):
        raise ValueError("Index outside partition domain")
    def at(table):
        read=table.read(idx)
        return None if read is None else {"storage":read[0],"element":read[1]}
    wanted,actual=at(target),[at(p) for p in parts]
    owners=[p for p in actual if p is not None]
    return wanted==w["target"] and actual==w["pieces"] and owners!=([] if wanted is None else [wanted])
