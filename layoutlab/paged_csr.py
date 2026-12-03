"""Import concrete FlashInfer-style CSR page metadata and validate append dispatch."""
class MetadataError(ValueError):
    """Malformed concrete CSR metadata."""


def int32s(values,label):
    if not isinstance(values,(list,tuple)) or any(type(v) is not int or not -(1<<31)<=v<(1<<31) for v in values):
        raise MetadataError(f"{label} must contain signed int32 values")
    return values


def from_csr(pool,indptr,indices,last_page_len,append_lengths):
    """The table describes the post-append sequence. Zero pages use last length zero."""
    indptr=int32s(indptr,"indptr")
    indices=int32s(indices,"indices")
    last_page_len=int32s(last_page_len,"last_page_len")
    append_lengths=int32s(append_lengths,"append_lengths")
    if not indptr or indptr[0]!=0 or indptr[-1]!=len(indices) or any(a>b for a,b in zip(indptr,indptr[1:])):
        raise MetadataError("indptr must partition the complete page-index array")
    if len(last_page_len)!=len(indptr)-1 or len(append_lengths)!=len(last_page_len):
        raise MetadataError("expected one last-page and append length per request")
    size=pool["page_size"]
    if type(size) is not int or size<=0: raise MetadataError("CSR import requires a concrete positive page size")
    requests=[]
    for i,(lo,hi) in enumerate(zip(indptr,indptr[1:])):
        pages=list(indices[lo:hi])
        last=last_page_len[i]
        if not (1<=last<=size if pages else last==0): raise MetadataError("invalid final page occupancy")
        n=(len(pages)-1)*size+last if pages else 0
        k=append_lengths[i]
        if not 0<=k<=n: raise MetadataError("invalid append length")
        requests.append(dict(pages=pages,length=n,append=k))
    return {"check":"paged_append","pool":dict(pool),"requests":requests}


def dispatch(spec,batch_indices,positions):
    """Check exact suffix coverage without materializing any unlisted token."""
    batch_indices=int32s(batch_indices,"batch_indices")
    positions=int32s(positions,"positions")
    if len(batch_indices)!=len(positions): raise MetadataError("dispatch columns differ in length")
    rows=spec["requests"]
    seen=[{} for _ in rows]
    for launch,(r,t) in enumerate(zip(batch_indices,positions,strict=True)):
        if not 0<=r<len(rows): return {"status":"refuted","issue":"unknown request","entry":launch,"request":r}
        n,k=rows[r]["length"],rows[r]["append"]
        if not n-k<=t<n:
            return {"status":"refuted","issue":"outside append suffix","entry":launch,"request":r,"token":t}
        if t in seen[r]:
            return {"status":"refuted","issue":"duplicate token","entries":[seen[r][t],launch],"request":r,"token":t}
        seen[r][t]=launch
    for r,row in enumerate(rows):
        if len(seen[r])==row["append"]: continue
        missing=row["length"]-row["append"]
        for t in sorted(seen[r]):
            if t!=missing: break
            missing+=1
        return {"status":"refuted","issue":"missing token","request":r,"token":missing}
    return {"status":"proved","entries":len(positions)}
