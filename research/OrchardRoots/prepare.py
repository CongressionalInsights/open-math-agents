"""Prepare the official reductions and their proved steps for one local import."""
from pathlib import Path
import hashlib

sources = {
    "Erdos1069.erdos_1069": ("606a2c0ed2a59094ed2bfb4352240faf650407e7", "SzTrotter"),
    "Green69.green_69.R1": ("a6efc2e4cd38c6178cdd937de53093357d74a206", "OMAReductions/R_Green69_green_69_R1"),
    "Green69.green_69.R1.H1": ("b82df423ce03466530c43a9ce725630e486f5509", "CaseTwo"),
    "Green69.green_69.R5": ("ce1d814d115ce8a26b75ef843cfd77d5441bc089", "OMAReductions/R_Green69_green_69_R5"),
    "Green69.green_69.R5.H1": ("26169030d2077cea6b34e9e71a01283c03d22b32", "Tripartite"),
    "Green69.green_69.R5.H2": ("a2d805574b9e1ac922da84e269f400c9c9f36edf", "Moments"),
    "R1": ("2a248dc3a627d1cac790dd49d5fd759cc994ddcf", "OMAReductions/R_Erdos101_erdos_101_R1"),
    "R1.H1.R1": ("94873fa299c47769adc692db39c94390d3982984", "OMAReductions/R_Erdos101_erdos_101_R1_H1_R1"),
    "R1.H1.R1.H2": ("4c4f871a8cc012548d4d9b13e3dfe289ae720dcf", "ExternalSecants"),
    "R1.H2": ("04e26227c6073ecd4e498c0185ae623153cca2b5", "AllFour"),
}
Path('OMAReductions').mkdir(exist_ok=True)
for step, (sha, module) in sources.items():
    node = step if step.startswith(('Green', 'Erdos')) else f'Erdos101.erdos_101.{step}'
    directory = 'reductions' if '/' in module else 'proofs'
    path = Path(__file__).resolve().parents[2] / directory / f'{node}.lean'
    data = path.read_bytes()
    if hashlib.sha1(f'blob {len(data)}\0'.encode() + data).hexdigest() != sha:
        raise ValueError(f'Git blob mismatch in {path}')
    source = data.decode()
    if '/' not in module:
        if source.count("theorem OMA.solution :") != 1:
            raise ValueError('Unexpected declaration count')
        source = source.replace("theorem OMA.solution :", f"theorem OMA.{module}Solution :")
    Path(module + '.lean').write_text(source)
    print(sha, module)
