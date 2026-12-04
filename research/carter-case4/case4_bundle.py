"""Pack or restore independent LRAT files and check them against the full digest."""
import argparse
import csv
import hashlib
import lzma
from pathlib import Path
from case4_shards import DIGEST


def run(mode, manifest, raw, packed, stream=None):
    if mode in ("pack", "unpack"):
        destination=packed if mode=="pack" else raw
        destination.mkdir(exist_ok=True,parents=True)
    digest=hashlib.sha256()
    offset=0
    with manifest.open() as mf:
        for i,r in enumerate(csv.DictReader(mf,delimiter="\t")):
            name=f"part-{i:04d}.lratb"
            if r["part"]!=name or int(r["offset"])!=offset:
                raise ValueError("invalid part order")
            disk=raw/name
            archive=packed/(name+".xz")
            if mode=="pack":
                data=disk.read_bytes()
                archive.write_bytes(lzma.compress(data,preset=5))
            data=lzma.decompress(archive.read_bytes())
            if len(data)!=int(r["bytes"]) or hashlib.sha256(data).hexdigest()!=r["sha256"]:
                raise ValueError(f"invalid part: {name}")
            if mode=="unpack":
                disk.write_bytes(data)
            if stream is not None:
                stream.write(data)
            digest.update(data)
            offset+=len(data)
    if digest.hexdigest()!=DIGEST:
        raise ValueError("restored certificate differs from case 4")
    print(f"Restored and checked {offset} bytes: {DIGEST}")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=["pack","unpack"])
    for a in ("manifest","raw","packed"):
        p.add_argument(a,type=Path)
    args=p.parse_args()
    run(args.mode,args.manifest,args.raw,args.packed)
